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

(declare-fun FStar.FunctionalExtensionality.feq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.is_restricted (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.on_domain (Universe Universe Term Term Term) Term)
(declare-fun FStar.FunctionalExtensionality.restricted_t (Universe Universe Term Term) Term)
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.SKIP () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.SKIP@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.Stop () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.Stop@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
; Constructor
(declare-fun PulseCore.IndirectionTheory.Mkfunctor (Universe Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@f (Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@fmap (Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp (Term) Term)
; Projector
(declare-fun PulseCore.IndirectionTheory.Mkfunctor_@fmap_id (Term) Term)
(declare-fun
 PulseCore.IndirectionTheory.compose
 (Universe Universe Universe Term Term Term Term Term)
 Term)
; Constructor
(declare-fun PulseCore.IndirectionTheory.functor (Universe Term) Term)
; token
(declare-fun PulseCore.IndirectionTheory.functor@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.id (Universe Term) Term)
(declare-fun PulseCore.IndirectionTheory.irred_true (Dummy_sort) Term)
(declare-fun PulseCore.IndirectionTheory.k_ (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.IndirectionTheory.k_.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.k_@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.pred_ (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_02546a65dbe76eb32e48ce8f2f760bad (Term Universe) Term)
(declare-fun Tm_abs_4624ff425b5710fe3df90857b1c077c0 (Universe Term Term Fuel) Term)
(declare-fun Tm_abs_4add5313efd0b22d4655cbc26833eb36 (Term Universe Term) Term)
(declare-fun Tm_abs_5a3faa86d9217d131d7445e3120e3d25 (Term Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_78979cd36e79961f7359eeabf6474cfa (Term Universe) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_af12566233365596cbbb68741a8c760a (Term Term Universe) Term)
(declare-fun Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b (Term Universe Universe Term) Term)
; n: nat -> Type
(declare-fun Tm_arrow_171ec88eb85789a6bb0303bde38bca65 (Universe) Term)
; m: nat{m < n} -> Type
(declare-fun Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 (Term Universe) Term)
; a: Type -> x: f a -> squash (fmap id == id)
(declare-fun Tm_arrow_4bf0a631e6491f25079bbdeed29184ea (Universe Term Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: knot_t m -> Type0
(declare-fun Tm_arrow_66d46c412881a321ab111cc4ebc43737 (Term Term Universe) Term)
; _: a -> Type
(declare-fun Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b (Term Universe) Term)
; _: a -> b
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
; ff: functor f -> _: nat -> Type
(declare-fun Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 (Universe) Term)
; a: Type -> b: Type -> c: Type -> b2c: (_: b -> c) -> a2b: (_: a -> b)   -> squash (compose (fmap b2c) (fmap a2b) == fmap (compose b2c a2b))
(declare-fun Tm_arrow_c9aec3290f0eea723b37d367bf73b34d (Universe Term Term) Term)
; x: a -> a
(declare-fun Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 (Universe Term) Term)
; _: Type -> Type
(declare-fun Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a (Universe) Term)
(declare-fun Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 (Universe Term Term Term) Term)
(declare-fun
 Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e
 (Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-PulseCore.IndirectionTheory.Mkfunctor ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 161)
  (=
   __@x0
   (PulseCore.IndirectionTheory.Mkfunctor
    (PulseCore.IndirectionTheory.Mkfunctor_@0 __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@f __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap_id __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (PulseCore.IndirectionTheory.k_.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @fuel_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named @fuel_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (PulseCore.IndirectionTheory.k_.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named @fuel_irrelevance_PulseCore.IndirectionTheory.k_.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'_eq; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_018a56918f9a5c36930213c110e55b9d))
  :named @kick_partial_app_018a56918f9a5c36930213c110e55b9d))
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
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.FunctionalExtensionality_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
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
; interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,36-27,55); use=PulseCore.IndirectionTheory.fst(27,36-27,55)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(27,36-27,55); use=PulseCore.IndirectionTheory.fst(27,36-27,55)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.nat) (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
; interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,52-19,79); use=PulseCore.IndirectionTheory.fst(19,52-19,79)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(19,52-19,79); use=PulseCore.IndirectionTheory.fst(19,52-19,79)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_type (U_succ @u2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x1 @u2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
; interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type (U_succ @u1))) (HasType @x5 (ApplyTT @x2 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u1 @x3 @x4 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type (U_succ @u1))) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
; interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,46); use=PulseCore.IndirectionTheory.fst(20,38-20,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x1 @x2 @u3))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(20,38-20,46); use=PulseCore.IndirectionTheory.fst(20,38-20,50)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (ApplyTT @x1 @x2)) (HasType (ApplyTT @x0 @x4) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x1 @x2 @u3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
; interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,13-21,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,13-21,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,22); use=PulseCore.IndirectionTheory.fsti(24,32-24,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,22); use=PulseCore.IndirectionTheory.fsti(24,32-24,38)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
; interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_type (U_succ @u1)))
          (HasType @x6 (Tm_type (U_succ @u1)))
          (HasType @x7 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x5 @x6 @u1))
          (HasType @x8 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x4 @x5 @u1)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)
          (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u1 @x2 @x4 @x5 @x6 @x3 @x7 @x8)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type (U_succ @u1))) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.2))
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type (U_succ @u1))) (HasType @x5 (Tm_type (U_succ @u1))))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.3))
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_type (U_succ @u1)))
          (HasType @x6 (Tm_type (U_succ @u1))))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.4))
      ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_type (U_succ @u1)))
          (HasType @x6 (Tm_type (U_succ @u1)))
          (HasType @x7 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x5 @x6 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
; interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,31-21,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x1 @u2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,31-21,32)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x1))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x1 @u2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
; interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type (U_succ @u1)))
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x3 @x4 @u1))
          (HasType @x6 (ApplyTT @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) (ApplyTT @x2 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type (U_succ @u1))) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.2))
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type (U_succ @u1))) (HasType @x4 (Tm_type (U_succ @u1))))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.3))
      ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type (U_succ @u1)))
          (HasType @x4 (Tm_type (U_succ @u1)))
          (HasType @x5 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x3 @x4 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
; interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,18-23,46); use=PulseCore.IndirectionTheory.fsti(23,18-23,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(23,18-23,46); use=PulseCore.IndirectionTheory.fsti(23,18-23,46)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type (U_succ @u1)))
         (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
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
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.NotAListLiteral; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral)
   (= FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.NotAListLiteral))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.SKIP; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP)
   (= FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.SKIP))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.Stop; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop)
   (= FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.Stop))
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
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 161 (Term_constr_id (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_PulseCore.IndirectionTheory.Mkfunctor))
  :named constructor_distinct_PulseCore.IndirectionTheory.Mkfunctor))
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 138 (Term_constr_id (PulseCore.IndirectionTheory.functor @u0 @x1)))
    :pattern ((PulseCore.IndirectionTheory.functor @u0 @x1))
    :qid constructor_distinct_PulseCore.IndirectionTheory.functor))
  :named constructor_distinct_PulseCore.IndirectionTheory.functor))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
      (PulseCore.IndirectionTheory.functor @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x6 @x3))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x6 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
       (PulseCore.IndirectionTheory.functor @u1 @x6)))
    :qid data_elim_PulseCore.IndirectionTheory.Mkfunctor))
  :named data_elim_PulseCore.IndirectionTheory.Mkfunctor))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u1 @x2 @x3)))
     (HasTypeFuel
      @u0
      (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
      (PulseCore.IndirectionTheory.functor @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
       (PulseCore.IndirectionTheory.functor @u1 @x2)))
    :qid data_typing_intro_PulseCore.IndirectionTheory.Mkfunctor@tok))
  :named data_typing_intro_PulseCore.IndirectionTheory.Mkfunctor@tok))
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
; Equation for PulseCore.IndirectionTheory.compose
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,4-20,11); use=PulseCore.IndirectionTheory.fsti(20,4-20,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      @u2
      @x3
      (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u0 @x5)
      (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x3 @x5 @u0 @u2 @x6 @x7)))
    :pattern ((PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_PulseCore.IndirectionTheory.compose))
  :named equation_PulseCore.IndirectionTheory.compose))
; Equation for PulseCore.IndirectionTheory.id
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,4-21,6); use=PulseCore.IndirectionTheory.fsti(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.id @u0 @x1)
     (FStar.FunctionalExtensionality.on_domain
      @u0
      @u0
      @x1
      (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u0)
      (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u0)))
    :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
    :qid equation_PulseCore.IndirectionTheory.id))
  :named equation_PulseCore.IndirectionTheory.id))
; Equation for PulseCore.IndirectionTheory.pred'
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,4-19,9); use=PulseCore.IndirectionTheory.fst(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4)
     (FStar.FunctionalExtensionality.restricted_t
      U_zero
      (U_succ @u0)
      (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x3)
      (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x3 @u0 @x4)))
    :pattern ((PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.pred_))
  :named equation_PulseCore.IndirectionTheory.pred_))
; Equation for fuel-instrumented recursive function: PulseCore.IndirectionTheory.k'
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
     (=
      (PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u1 @x2 @x3 @u0)))
    :weight 0
    :pattern ((PulseCore.IndirectionTheory.k_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named equation_with_fuel_PulseCore.IndirectionTheory.k_.fuel_instrumented))
; fresh token
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe))
   (! (= 139 (Term_constr_id (PulseCore.IndirectionTheory.functor@tok @u0)))
    :pattern ((PulseCore.IndirectionTheory.functor@tok @u0))
    :qid fresh_token_PulseCore.IndirectionTheory.functor@tok))
  :named fresh_token_PulseCore.IndirectionTheory.functor@tok))
; inversion axiom
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.IndirectionTheory.functor @u2 @x3))
     (and
      (is-PulseCore.IndirectionTheory.Mkfunctor @x1)
      (= @u2 (PulseCore.IndirectionTheory.Mkfunctor_@0 @x1))
      (= @x3 (PulseCore.IndirectionTheory.Mkfunctor_@f @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.IndirectionTheory.functor @u2 @x3)))
    :qid fuel_guarded_inversion_PulseCore.IndirectionTheory.functor))
  :named fuel_guarded_inversion_PulseCore.IndirectionTheory.functor))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.k_@tok @u0)
     (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u0))
    :pattern ((PulseCore.IndirectionTheory.k_@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.k_))
  :named function_token_typing_PulseCore.IndirectionTheory.k_))
; haseq for Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
  :named haseqTm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
; haseq for Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
  :named haseqTm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
   (Valid (Prims.hasEq U_zero Prims.bool)))
  :named haseqTm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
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
; interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,38-21,39); use=PulseCore.IndirectionTheory.fsti(21,43-21,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u2) @x0) @x0)
    :pattern ((ApplyTT (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x1 @u2) @x0))
    :qid interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
  :named interpretation_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
; interpretation_Tm_abs_4624ff425b5710fe3df90857b1c077c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@u4 Fuel))
   (! (=
     (ApplyTT (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u1 @x2 @x3 @u4) @x0)
     (let ((@lb5 (PulseCore.IndirectionTheory.irred_true Dummy_value)))
      (ite
       (= @lb5 (BoxBool true))
       (ApplyTT
        @x2
        (PulseCore.IndirectionTheory.pred_
         @u1
         @x2
         @x3
         @x0
         (PulseCore.IndirectionTheory.k_.fuel_instrumented @u4 @u1 @x2 @x3)))
       (Tm_type @u1))))
    :pattern ((ApplyTT (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u1 @x2 @x3 @u4) @x0))
    :qid interpretation_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
  :named interpretation_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
; interpretation_Tm_abs_4add5313efd0b22d4655cbc26833eb36
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,55); use=PulseCore.IndirectionTheory.fst(20,38-20,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x1 @u2 @x3) @x0)
     (FStar.FunctionalExtensionality.restricted_t
      (U_succ @u2)
      U_zero
      (ApplyTT @x3 @x0)
      (Tm_abs_af12566233365596cbbb68741a8c760a @x3 @x0 @u2)))
    :pattern ((ApplyTT (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
  :named interpretation_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
; interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,76-20,83); use=PulseCore.IndirectionTheory.fsti(20,76-20,83)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x1 @x2 @u3 @u4 @x5 @x6) @x0)
     (ApplyTT @x5 (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x1 @x2 @u3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
  :named interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
; interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(21,15-21,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u2) @x0) @x1)
    :pattern ((ApplyTT (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u2) @x0))
    :qid interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
  :named interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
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
; interpretation_Tm_abs_af12566233365596cbbb68741a8c760a
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fst(20,47-20,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (= (ApplyTT (Tm_abs_af12566233365596cbbb68741a8c760a @x1 @x2 @u3) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_af12566233365596cbbb68741a8c760a @x1 @x2 @u3) @x0))
    :qid interpretation_Tm_abs_af12566233365596cbbb68741a8c760a))
  :named interpretation_Tm_abs_af12566233365596cbbb68741a8c760a))
; interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.FunctionalExtensionality.op_Hat_Subtraction_Greater; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FunctionalExtensionality.fsti(111,70-111,71)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0) @x4)
    :pattern ((ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! (and
   ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
   (forall ((@u0 Universe))
    (! (IsTotFun (PulseCore.IndirectionTheory.functor@tok @u0))
     :pattern ((PulseCore.IndirectionTheory.functor@tok @u0))
     :qid kinding_PulseCore.IndirectionTheory.functor@tok))
   ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType (PulseCore.IndirectionTheory.functor @u0 @x1) (Tm_type (U_succ (U_succ @u0)))))
     :pattern ((PulseCore.IndirectionTheory.functor @u0 @x1))
     :qid kinding_PulseCore.IndirectionTheory.functor@tok.1)))
  :named kinding_PulseCore.IndirectionTheory.functor@tok))
; kinding_Tm_arrow_171ec88eb85789a6bb0303bde38bca65
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,36-27,55); use=PulseCore.IndirectionTheory.fst(27,36-27,55)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
  :named kinding_Tm_arrow_171ec88eb85789a6bb0303bde38bca65))
; kinding_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,52-19,79); use=PulseCore.IndirectionTheory.fst(19,52-19,79)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x0 @u1) (Tm_type (U_succ (U_succ @u1))))
    :pattern
     ((HasType (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x0 @u1) (Tm_type (U_succ (U_succ @u1)))))
    :qid kinding_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
  :named kinding_Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69))
; kinding_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,14-25,65); use=PulseCore.IndirectionTheory.fsti(25,14-25,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u0 @x1 @x2)
     (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_4bf0a631e6491f25079bbdeed29184ea @u0 @x1 @x2)
       (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
  :named kinding_Tm_arrow_4bf0a631e6491f25079bbdeed29184ea))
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
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.FunctionalExtensionality.on; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,8-123,12); use=FStar.FunctionalExtensionality.fsti(123,25-123,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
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
; kinding_Tm_arrow_66d46c412881a321ab111cc4ebc43737
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,46); use=PulseCore.IndirectionTheory.fst(20,38-20,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x0 @x1 @u2) (Tm_type (U_succ @u2)))
    :pattern
     ((HasType (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x0 @x1 @u2) (Tm_type (U_succ @u2))))
    :qid kinding_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
  :named kinding_Tm_arrow_66d46c412881a321ab111cc4ebc43737))
; kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,13-21,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1)))
    :pattern ((HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,22); use=PulseCore.IndirectionTheory.fsti(24,32-24,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type (U_succ @u2)))
    :pattern
     ((HasType (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x0 @x1 @u2) (Tm_type (U_succ @u2))))
    :qid kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
  :named kinding_Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0))
; kinding_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,19-27,32); use=PulseCore.IndirectionTheory.fst(27,12-27,55)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
  :named kinding_Tm_arrow_c4ce80ba60922d04bce05f40d03bb9f7))
; kinding_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(26,14-27,68); use=PulseCore.IndirectionTheory.fsti(26,16-27,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u0 @x1 @x2)
     (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_c9aec3290f0eea723b37d367bf73b34d @u0 @x1 @x2)
       (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
  :named kinding_Tm_arrow_c9aec3290f0eea723b37d367bf73b34d))
; kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,31-21,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
  :named kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,10-24,53); use=PulseCore.IndirectionTheory.fsti(24,12-24,53)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u0 @x1) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u0 @x1) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
  :named kinding_Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551))
; kinding_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,18-23,46); use=PulseCore.IndirectionTheory.fsti(23,18-23,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
  :named kinding_Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a))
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
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
  :named non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
  :named non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.lift_div_tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
    (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp @u0 @x1)))
       (HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
  :named non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@0
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @u0)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@0))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@f
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@f))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@f))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@fmap
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp))
; Projection inverse
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.Mkfunctor_@fmap_id
      (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_id))
  :named projection_inverse_PulseCore.IndirectionTheory.Mkfunctor_@fmap_id))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
      (=
       (ApplyTT (ApplyTT (ApplyTT @x3 @x4) @x4) (PulseCore.IndirectionTheory.id (U_succ @u2) @x4))
       (PulseCore.IndirectionTheory.id (U_succ @u2) (ApplyTT @x5 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
  :named refinement_interpretation_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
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
      (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ @u2)
        (U_succ @u2)
        (U_succ @u2)
        (ApplyTT @x3 @x4)
        (ApplyTT @x3 @x5)
        (ApplyTT @x3 @x6)
        (ApplyTT (ApplyTT (ApplyTT @x7 @x5) @x6) @x8)
        (ApplyTT (ApplyTT (ApplyTT @x7 @x4) @x5) @x9))
       (ApplyTT
        (ApplyTT (ApplyTT @x7 @x4) @x6)
        (PulseCore.IndirectionTheory.compose
         (U_succ @u2)
         (U_succ @u2)
         (U_succ @u2)
         @x4
         @x5
         @x6
         @x8
         @x9)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
  :named refinement_interpretation_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(25,29-25,38); use=PulseCore.IndirectionTheory.fst(25,29-25,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1)
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=PulseCore.IndirectionTheory.fst(25,29-25,30); use=PulseCore.IndirectionTheory.fst(25,36-25,37)
      (BoxBool_proj_0 @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
    :qid refinement_interpretation_Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
  :named refinement_interpretation_Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fsti(25,38-25,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
  :named refinement_kinding_Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fsti(27,11-27,68)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
  :named refinement_kinding_Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! (HasType Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; subterm ordering
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
      (PulseCore.IndirectionTheory.functor @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.IndirectionTheory.Mkfunctor @u1 @x2 @x3 @x4 @x5)
       (PulseCore.IndirectionTheory.functor @u1 @x6)))
    :qid subterm_ordering_PulseCore.IndirectionTheory.Mkfunctor))
  :named subterm_ordering_PulseCore.IndirectionTheory.Mkfunctor))
; name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (PulseCore.IndirectionTheory.functor@tok @u0) @x1)
     (PulseCore.IndirectionTheory.functor @u0 @x1))
    :pattern ((ApplyTT (PulseCore.IndirectionTheory.functor@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.functor @u0 @x1))
    :qid token_correspondence_PulseCore.IndirectionTheory.functor@tok))
  :named token_correspondence_PulseCore.IndirectionTheory.functor@tok))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2)
       (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
      :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.IndirectionTheory.k_.1))
    :pattern ((PulseCore.IndirectionTheory.k_@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.k_))
  :named token_correspondence_PulseCore.IndirectionTheory.k_))
; Typing correspondence of token to term
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
      (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
     (HasType
      (PulseCore.IndirectionTheory.k_.fuel_instrumented @u0 @u1 @x2 @x3)
      (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u1)))
    :pattern ((PulseCore.IndirectionTheory.k_.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
  :named token_correspondence_PulseCore.IndirectionTheory.k_.fuel_instrumented))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,4-20,11); use=PulseCore.IndirectionTheory.fsti(20,4-20,11)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u1 @u2))
      (HasType @x7 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u0 @u1)))
     (HasType
      (PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.FunctionalExtensionality.restricted_t
       @u0
       @u2
       @x3
       (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x3 @u2 @u0 @x5))))
    :pattern ((PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_PulseCore.IndirectionTheory.compose))
  :named typing_PulseCore.IndirectionTheory.compose))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,4-21,6); use=PulseCore.IndirectionTheory.fsti(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (PulseCore.IndirectionTheory.id @u0 @x1)
      (FStar.FunctionalExtensionality.restricted_t
       @u0
       @u0
       @x1
       (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u0))))
    :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
    :qid typing_PulseCore.IndirectionTheory.id))
  :named typing_PulseCore.IndirectionTheory.id))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.irred_true; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(25,16-25,26); use=PulseCore.IndirectionTheory.fst(25,16-25,26)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (PulseCore.IndirectionTheory.irred_true @u0)
     Tm_refine_5d9bf5d7cc2ce88236eff1a063369fa1)
    :pattern ((PulseCore.IndirectionTheory.irred_true @u0))
    :qid typing_PulseCore.IndirectionTheory.irred_true))
  :named typing_PulseCore.IndirectionTheory.irred_true))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(27,8-27,10); use=PulseCore.IndirectionTheory.fst(27,8-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1)))
     (HasType
      (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
      (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0)))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheory.k_))
  :named typing_PulseCore.IndirectionTheory.k_))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,4-19,9); use=PulseCore.IndirectionTheory.fst(19,4-19,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x3 @u0)))
     (HasType (PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.IndirectionTheory.pred_ @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.pred_))
  :named typing_PulseCore.IndirectionTheory.pred_))
; typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,38-21,39); use=PulseCore.IndirectionTheory.fsti(21,43-21,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x0 @u1)
     (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1))
    :pattern ((Tm_abs_02546a65dbe76eb32e48ce8f2f760bad @x0 @u1))
    :qid typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
  :named typing_Tm_abs_02546a65dbe76eb32e48ce8f2f760bad))
; typing_Tm_abs_4624ff425b5710fe3df90857b1c077c0
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(28,11-28,82); use=PulseCore.IndirectionTheory.fst(28,11-28,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@u3 Fuel))
   (! (HasType
     (Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u0 @x1 @x2 @u3)
     (Tm_arrow_171ec88eb85789a6bb0303bde38bca65 @u0))
    :pattern ((Tm_abs_4624ff425b5710fe3df90857b1c077c0 @u0 @x1 @x2 @u3))
    :qid typing_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
  :named typing_Tm_abs_4624ff425b5710fe3df90857b1c077c0))
; typing_Tm_abs_4add5313efd0b22d4655cbc26833eb36
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(20,38-20,55); use=PulseCore.IndirectionTheory.fst(20,38-20,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x0 @u1 @x2)
     (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x0 @u1))
    :pattern ((Tm_abs_4add5313efd0b22d4655cbc26833eb36 @x0 @u1 @x2))
    :qid typing_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
  :named typing_Tm_abs_4add5313efd0b22d4655cbc26833eb36))
; typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,76-20,83); use=PulseCore.IndirectionTheory.fsti(20,76-20,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x0 @x1 @u2 @u3 @x4 @x5)
     (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x0 @x1 @u2 @u3 @x4 @x5))
    :qid typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
  :named typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
; typing_Tm_abs_78979cd36e79961f7359eeabf6474cfa
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(21,15-21,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x0 @u1)
     (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1))
    :pattern ((Tm_abs_78979cd36e79961f7359eeabf6474cfa @x0 @u1))
    :qid typing_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
  :named typing_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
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
; typing_Tm_abs_af12566233365596cbbb68741a8c760a
;;; Fact-ids: Name PulseCore.IndirectionTheory.pred'; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fst(20,47-20,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType
     (Tm_abs_af12566233365596cbbb68741a8c760a @x0 @x1 @u2)
     (Tm_arrow_66d46c412881a321ab111cc4ebc43737 @x0 @x1 @u2))
    :pattern ((Tm_abs_af12566233365596cbbb68741a8c760a @x0 @x1 @u2))
    :qid typing_Tm_abs_af12566233365596cbbb68741a8c760a))
  :named typing_Tm_abs_af12566233365596cbbb68741a8c760a))
; typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.FunctionalExtensionality.op_Hat_Subtraction_Greater; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FunctionalExtensionality.fsti(111,70-111,71)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term))
   (! (HasType
     (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3)
     (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x0 @u1 @u2))
    :pattern ((Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x0 @u1 @u2 @x3))
    :qid typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named typing_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
  :named @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))

(declare-fun Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(33,2-33,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
  :named refinement_kinding_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(33,2-33,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(33,2-33,7)
      (=
       (ApplyTT
        (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u2) @x3) @x4)
        (FStar.Ghost.reveal U_zero Prims.nat @x5))
       (ApplyTT
        @x3
        (PulseCore.IndirectionTheory.pred_
         @u2
         @x3
         @x4
         (FStar.Ghost.reveal U_zero Prims.nat @x5)
         (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
  :named refinement_interpretation_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
; haseq for Tm_refine_fca2d4f3e7c75db75971b626d6da1e60
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(33,2-33,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fca2d4f3e7c75db75971b626d6da1e60))
  :named haseqTm_refine_fca2d4f3e7c75db75971b626d6da1e60))


; Encoding query formula : forall (f: (_: Type -> Type))
;   (ff: PulseCore.IndirectionTheory.functor f)
;   (n: FStar.Ghost.erased Prims.nat)
;   (x: PulseCore.IndirectionTheory.k' ff n).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheory.k' ff n ==
;         f (PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff))))
;     (any_result:
;     Prims.squash (PulseCore.IndirectionTheory.k' ff n ==
;         f (PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff)))).
;     Prims.has_type x
;       (f (PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let k'_unfold’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a a))
       (HasType @x1 (PulseCore.IndirectionTheory.functor a @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType
        @x3
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok a) @x0) @x1)
         (FStar.Ghost.reveal U_zero Prims.nat @x2))))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(33,2-33,15)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 a @x0 @x1 @x2))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(33,2-33,15)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 a @x0 @x1 @x2))
            ;; def=PulseCore.IndirectionTheory.fst(32,62-32,63); use=PulseCore.IndirectionTheory.fst(33,14-33,15)
            (or
             label_1
             (HasType
              @x3
              (ApplyTT
               @x0
               (PulseCore.IndirectionTheory.pred_
                a
                @x0
                @x1
                (FStar.Ghost.reveal U_zero Prims.nat @x2)
                (PulseCore.IndirectionTheory.k_ a @x0 @x1))))))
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

; QUERY ID: (PulseCore.IndirectionTheory.k'_unfold, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'_unfold; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_e48ed6b619d9f5ecf5e23520fcbaa371))
  :named @kick_partial_app_e48ed6b619d9f5ecf5e23520fcbaa371))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
  :named @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
(declare-fun Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(36,2-36,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
  :named refinement_kinding_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(36,2-36,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(36,2-36,7)
      (=
       (ApplyTT
        (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u2) @x3) @x4)
        (FStar.Ghost.reveal U_zero Prims.nat @x5))
       (ApplyTT
        @x3
        (PulseCore.IndirectionTheory.pred_
         @u2
         @x3
         @x4
         (FStar.Ghost.reveal U_zero Prims.nat @x5)
         (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
  :named refinement_interpretation_Tm_refine_fca2d4f3e7c75db75971b626d6da1e60))
; haseq for Tm_refine_fca2d4f3e7c75db75971b626d6da1e60
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(30,51-30,86); use=PulseCore.IndirectionTheory.fst(36,2-36,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_fca2d4f3e7c75db75971b626d6da1e60))
  :named haseqTm_refine_fca2d4f3e7c75db75971b626d6da1e60))



; Encoding query formula : forall (f: (_: Type -> Type))
;   (ff: PulseCore.IndirectionTheory.functor f)
;   (n: FStar.Ghost.erased Prims.nat)
;   (x: f (PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff))).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheory.k' ff n ==
;         f (PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff))))
;     (any_result:
;     Prims.squash (PulseCore.IndirectionTheory.k' ff n ==
;         f (PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff)))).
;     Prims.has_type x (PulseCore.IndirectionTheory.k' ff n)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let k'_fold’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a a))
       (HasType @x1 (PulseCore.IndirectionTheory.functor a @x0))
       (HasType @x2 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType
        @x3
        (ApplyTT
         @x0
         (PulseCore.IndirectionTheory.pred_
          a
          @x0
          @x1
          (FStar.Ghost.reveal U_zero Prims.nat @x2)
          (PulseCore.IndirectionTheory.k_ a @x0 @x1)))))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(36,2-36,15)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 a @x0 @x1 @x2))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(36,2-36,15)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (Tm_refine_fca2d4f3e7c75db75971b626d6da1e60 a @x0 @x1 @x2))
            ;; def=PulseCore.IndirectionTheory.fst(35,60-35,61); use=PulseCore.IndirectionTheory.fst(36,14-36,15)
            (or
             label_1
             (HasType
              @x3
              (ApplyTT
               (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok a) @x0) @x1)
               (FStar.Ghost.reveal U_zero Prims.nat @x2)))))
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

; QUERY ID: (PulseCore.IndirectionTheory.k'_fold, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun Prims.Mkdtuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@0 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@1 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@_1 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@_2 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@a (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@b (Term) Term)
; Constructor
(declare-fun Prims.dtuple2 (Universe Universe Term Term) Term)
; token
(declare-fun Prims.dtuple2@tok (Universe Universe) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.knot_t (Universe Term Term) Term)
(declare-fun Tm_abs_110d9e25abb488e76870e07f303d5112 (Universe Term Term) Term)
; m: Ghost.erased nat -> Prims.GTot Type
(declare-fun Tm_arrow_d2f6250a4e746e81f691f7381da39234 (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-Prims.Mkdtuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 266)
  (=
   __@x0
   (Prims.Mkdtuple2
    (Prims.Mkdtuple2_@0 __@x0)
    (Prims.Mkdtuple2_@1 __@x0)
    (Prims.Mkdtuple2_@a __@x0)
    (Prims.Mkdtuple2_@b __@x0)
    (Prims.Mkdtuple2_@_1 __@x0)
    (Prims.Mkdtuple2_@_2 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_5903e27d289a924ba891353d9f37bc0b))
  :named @kick_partial_app_5903e27d289a924ba891353d9f37bc0b))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'_fold; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_6fafb1cdbb8c08e376205d0d4db62e18))
  :named @kick_partial_app_6fafb1cdbb8c08e376205d0d4db62e18))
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
; interpretation_Tm_arrow_d2f6250a4e746e81f691f7381da39234
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,36-38,52); use=PulseCore.IndirectionTheory.fst(38,33-38,65)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d2f6250a4e746e81f691f7381da39234 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(38,36-38,52); use=PulseCore.IndirectionTheory.fst(38,33-38,65)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.Ghost.erased U_zero Prims.nat))
         (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d2f6250a4e746e81f691f7381da39234.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d2f6250a4e746e81f691f7381da39234 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d2f6250a4e746e81f691f7381da39234))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_d2f6250a4e746e81f691f7381da39234))
; Assumption: Prims.dtuple2__uu___haseq
;;; Fact-ids: Name Prims.dtuple2__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
        (forall ((@x4 Term) (@x5 Term))
         (! (implies
           (and (HasType @x4 @x2) (HasType @x5 (ApplyTT @x3 @x4)))
           (and (Valid (Prims.hasEq @u0 @x2)) (Valid (Prims.hasEq @u1 (ApplyTT @x3 @x4)))))
          :qid assumption_Prims.dtuple2__uu___haseq.2)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_Prims.dtuple2__uu___haseq.1))
    :qid assumption_Prims.dtuple2__uu___haseq))
  :named assumption_Prims.dtuple2__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 266 (Term_constr_id (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Prims.Mkdtuple2))
  :named constructor_distinct_Prims.Mkdtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 257 (Term_constr_id (Prims.dtuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Prims.dtuple2))
  :named constructor_distinct_Prims.dtuple2))
; data constructor typing elim
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x7 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (ApplyTT @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_Prims.Mkdtuple2))
  :named data_elim_Prims.Mkdtuple2))
; data constructor typing intro
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 (ApplyTT @x4 @x5)))
     (HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Prims.Mkdtuple2@tok))
  :named data_typing_intro_Prims.Mkdtuple2@tok))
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
; Equation for PulseCore.IndirectionTheory.knot_t
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,5-38,11); use=PulseCore.IndirectionTheory.fst(38,5-38,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2)
     (Prims.dtuple2
      U_zero
      (U_succ @u0)
      (FStar.Ghost.erased U_zero Prims.nat)
      (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)))
    :pattern ((PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2))
    :qid equation_PulseCore.IndirectionTheory.knot_t))
  :named equation_PulseCore.IndirectionTheory.knot_t))
; fresh token
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 258 (Term_constr_id (Prims.dtuple2@tok @u0 @u1)))
    :pattern ((Prims.dtuple2@tok @u0 @u1))
    :qid fresh_token_Prims.dtuple2@tok))
  :named fresh_token_Prims.dtuple2@tok))
; inversion axiom
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5))
     (and
      (is-Prims.Mkdtuple2 @x1)
      (= @u2 (Prims.Mkdtuple2_@0 @x1))
      (= @u3 (Prims.Mkdtuple2_@1 @x1))
      (= @x4 (Prims.Mkdtuple2_@a @x1))
      (= @x5 (Prims.Mkdtuple2_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Prims.dtuple2))
  :named fuel_guarded_inversion_Prims.dtuple2))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; interpretation_Tm_abs_110d9e25abb488e76870e07f303d5112
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(38,55-38,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_110d9e25abb488e76870e07f303d5112 @u1 @x2 @x3) @x0)
     (ApplyTT
      (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u1) @x2) @x3)
      (FStar.Ghost.reveal U_zero Prims.nat @x0)))
    :pattern ((ApplyTT (Tm_abs_110d9e25abb488e76870e07f303d5112 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_110d9e25abb488e76870e07f303d5112))
  :named interpretation_Tm_abs_110d9e25abb488e76870e07f303d5112))
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Prims.dtuple2@tok @u0 @u1))
     :pattern ((Prims.dtuple2@tok @u0 @u1))
     :qid kinding_Prims.dtuple2@tok))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :qid kinding_Prims.dtuple2@tok.1))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
      (HasType (Prims.dtuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
     :qid kinding_Prims.dtuple2@tok.2)))
  :named kinding_Prims.dtuple2@tok))
; kinding_Tm_arrow_d2f6250a4e746e81f691f7381da39234
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,36-38,52); use=PulseCore.IndirectionTheory.fst(38,33-38,65)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d2f6250a4e746e81f691f7381da39234 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_d2f6250a4e746e81f691f7381da39234 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_d2f6250a4e746e81f691f7381da39234))
  :named kinding_Tm_arrow_d2f6250a4e746e81f691f7381da39234))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@0 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@0))
  :named projection_inverse_Prims.Mkdtuple2_@0))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@1))
  :named projection_inverse_Prims.Mkdtuple2_@1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_1))
  :named projection_inverse_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_2 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_2))
  :named projection_inverse_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@a (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@a))
  :named projection_inverse_Prims.Mkdtuple2_@a))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@b (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@b))
  :named projection_inverse_Prims.Mkdtuple2_@b))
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
; subterm ordering
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Prims.Mkdtuple2))
  :named subterm_ordering_Prims.Mkdtuple2))
; name-token correspondence
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3) (Prims.dtuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_Prims.dtuple2@tok))
  :named token_correspondence_Prims.dtuple2@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,5-38,11); use=PulseCore.IndirectionTheory.fst(38,5-38,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1)))
     (HasType (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheory.knot_t))
  :named typing_PulseCore.IndirectionTheory.knot_t))
; typing_Tm_abs_110d9e25abb488e76870e07f303d5112
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(38,55-38,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)
     (Tm_arrow_d2f6250a4e746e81f691f7381da39234 @u0))
    :pattern ((Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2))
    :qid typing_Tm_abs_110d9e25abb488e76870e07f303d5112))
  :named typing_Tm_abs_110d9e25abb488e76870e07f303d5112))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
  :named @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))



; Encoding query formula : forall (f: (_: Type -> Type))
;   (ff: PulseCore.IndirectionTheory.functor f)
;   (n: Prims.nat)
;   (x: PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff)).
;   (* - Could not prove post-condition *)
;   forall (_: PulseCore.IndirectionTheory.knot_t ff).
;     (* - Could not prove post-condition *)
;     forall (b: FStar.Ghost.erased Prims.nat) (b: PulseCore.IndirectionTheory.k' ff b).
;       _ == (| b, b |) ==>
;       (forall (any_result: Prims.bool).
;           b < n == any_result ==>
;           (forall (k: Prims.pure_post Prims.prop).
;               (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;               b < n == true ==> (forall (any_result: Prims.nat). b == any_result ==> b < n)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unpack_pred’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a a))
       (HasType @x1 (PulseCore.IndirectionTheory.functor a @x0))
       (HasType @x2 Prims.nat)
       (HasType
        @x3
        (PulseCore.IndirectionTheory.pred_ a @x0 @x1 @x2 (PulseCore.IndirectionTheory.k_ a @x0 @x1))))
      ;; def=PulseCore.IndirectionTheory.fst(41,2-41,84); use=PulseCore.IndirectionTheory.fst(41,2-41,84)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.IndirectionTheory.knot_t a @x0 @x1))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (FStar.Ghost.erased U_zero Prims.nat))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType
                 @x6
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok a) @x0) @x1)
                  (FStar.Ghost.reveal U_zero Prims.nat @x5)))
                ;; def=PulseCore.IndirectionTheory.fst(41,42-41,50); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
                (=
                 @x4
                 (Prims.Mkdtuple2
                  U_zero
                  (U_succ a)
                  (FStar.Ghost.erased U_zero Prims.nat)
                  (Tm_abs_110d9e25abb488e76870e07f303d5112 a @x0 @x1)
                  @x5
                  @x6)))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 Prims.bool)
                   ;; def=PulseCore.IndirectionTheory.fst(41,57-41,62); use=PulseCore.IndirectionTheory.fst(41,57-41,62)
                   (= (Prims.op_LessThan (FStar.Ghost.reveal U_zero Prims.nat @x5) @x2) @x7))
                  ;; def=PulseCore.IndirectionTheory.fst(41,2-41,84); use=PulseCore.IndirectionTheory.fst(41,2-41,84)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (Prims.pure_post U_zero Prims.prop))
                      ;; def=Prims.fst(368,29-368,90); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
                      (forall ((@x9 Term))
                       (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
                         (ApplyTT @x8 @x9))
                        :pattern ((ApplyTT @x8 @x9))
                        :qid @query.6))
                      ;; def=PulseCore.IndirectionTheory.fst(41,57-41,62); use=PulseCore.IndirectionTheory.fst(41,57-41,62)
                      (=
                       (Prims.op_LessThan (FStar.Ghost.reveal U_zero Prims.nat @x5) @x2)
                       (BoxBool true)))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 Prims.nat)
                         ;; def=PulseCore.IndirectionTheory.fst(20,15-41,45); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
                         (= (FStar.Ghost.reveal U_zero Prims.nat @x5) @x9))
                        ;; def=PulseCore.IndirectionTheory.fst(20,23-20,26); use=PulseCore.IndirectionTheory.fst(41,70-41,71)
                        (or
                         label_1
                         ;; def=PulseCore.IndirectionTheory.fst(20,23-20,26); use=PulseCore.IndirectionTheory.fst(41,70-41,71)
                         (<
                          (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x5))
                          (BoxInt_proj_0 @x2))))
                       :qid @query.7)))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (PulseCore.IndirectionTheory.unpack_pred, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_False () Term)
(declare-fun PulseCore.IndirectionTheory.pack_pred (Universe Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.pack_pred@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.predicate (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.unpack_pred (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_1abd60277e864826505399590ddc0c2a (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484 (Term Universe Term Term) Term)
(declare-fun Tm_abs_7dd8537695417bfd980a27ddb8ec4010 (Universe Term Term Term) Term)
(declare-fun Tm_abs_bdae226e4e2043d4d0e4cff5864d634a (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_ca06bc290d088d4d30821c54e8f5d170 (Universe Term Term) Term)
(declare-fun Tm_abs_e8d4553c4e8f63b1502e441c41d2a371 (Universe Term Term Term) Term)
(declare-fun Tm_abs_f074ac4fa64edd32db6f3242f364c722 (Universe Term Term Term Term) Term)
; m: nat{m < n} -> restricted_t (k' ff m) (fun _ -> prop)
(declare-fun Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50 (Term Universe Term Term) Term)
; h: k' ff m -> Type0
(declare-fun Tm_arrow_5741e43135d30e8e713dc97e7e1d7796 (Universe Term Term Term) Term)
; h: k' ff m -> prop
(declare-fun Tm_arrow_5ef6573182c2e4611e0fd92827fce905 (Universe Term Term Term) Term)
; h: k' ff m -> Type0
(declare-fun Tm_arrow_7e63683237f4285857806aa8f5855436 (Universe Term Term Term) Term)
; _: knot_t ff -> Type0
(declare-fun Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5 (Universe Term Term) Term)
; _: knot_t ff -> prop
(declare-fun Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 (Universe Term Term) Term)
; n: nat -> x: predicate ff -> pred' ff n (k' ff)
(declare-fun Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d (Universe) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_6e0b4245a83afc72fad1a478af45f3f9))
  :named @kick_partial_app_6e0b4245a83afc72fad1a478af45f3f9))
; interpretation_Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(44,9-44,22); use=PulseCore.IndirectionTheory.fst(44,2-44,8)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50 @x1 @u2 @x3 @x4))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(44,9-44,22); use=PulseCore.IndirectionTheory.fst(44,2-44,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType
          (ApplyTT @x0 @x5)
          (FStar.FunctionalExtensionality.restricted_t
           (U_succ @u2)
           U_zero
           (ApplyTT
            (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u2) @x3) @x4)
            (FStar.Ghost.reveal U_zero Prims.nat (FStar.Ghost.hide U_zero Prims.nat @x5)))
           (Tm_abs_e8d4553c4e8f63b1502e441c41d2a371 @u2 @x3 @x4 @x5))))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50 @x1 @u2 @x3 @x4)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50))
; interpretation_Tm_arrow_5741e43135d30e8e713dc97e7e1d7796
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,2-44,8)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5741e43135d30e8e713dc97e7e1d7796 @u1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,2-44,8)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (ApplyTT
           (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u1) @x2) @x3)
           (FStar.Ghost.reveal U_zero Prims.nat (FStar.Ghost.hide U_zero Prims.nat @x4))))
         (HasType (ApplyTT @x0 @x5) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_5741e43135d30e8e713dc97e7e1d7796.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5741e43135d30e8e713dc97e7e1d7796 @u1 @x2 @x3 @x4)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_5741e43135d30e8e713dc97e7e1d7796))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_5741e43135d30e8e713dc97e7e1d7796))
; interpretation_Tm_arrow_5ef6573182c2e4611e0fd92827fce905
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5ef6573182c2e4611e0fd92827fce905 @u1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u1) @x2) @x3) @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_5ef6573182c2e4611e0fd92827fce905.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5ef6573182c2e4611e0fd92827fce905 @u1 @x2 @x3 @x4)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_5ef6573182c2e4611e0fd92827fce905))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_5ef6573182c2e4611e0fd92827fce905))
; interpretation_Tm_arrow_7e63683237f4285857806aa8f5855436
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7e63683237f4285857806aa8f5855436 @u1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u1) @x2) @x3) @x4))
         (HasType (ApplyTT @x0 @x5) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7e63683237f4285857806aa8f5855436.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7e63683237f4285857806aa8f5855436 @u1 @x2 @x3 @x4)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7e63683237f4285857806aa8f5855436))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_7e63683237f4285857806aa8f5855436))
; interpretation_Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5
;;; Fact-ids: Name PulseCore.IndirectionTheory.predicate; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,39-31,48); use=PulseCore.IndirectionTheory.fsti(31,39-31,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(31,39-31,48); use=PulseCore.IndirectionTheory.fsti(31,39-31,52)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.IndirectionTheory.knot_t @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5 @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5))
; interpretation_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(41,9-41,20); use=PulseCore.IndirectionTheory.fst(41,2-41,8)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(41,9-41,20); use=PulseCore.IndirectionTheory.fst(41,2-41,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.IndirectionTheory.knot_t @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225))
; interpretation_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,37-43,56); use=PulseCore.IndirectionTheory.fst(43,15-43,78)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(19,37-43,56); use=PulseCore.IndirectionTheory.fst(43,15-43,78)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 Prims.nat)
          (HasType @x5 (PulseCore.IndirectionTheory.predicate @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.IndirectionTheory.pred_
           @u1
           @x2
           @x3
           @x4
           (PulseCore.IndirectionTheory.k_ @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fst(19,37-43,56); use=PulseCore.IndirectionTheory.fst(43,15-43,78)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d.2))
      ;; def=PulseCore.IndirectionTheory.fst(19,37-43,56); use=PulseCore.IndirectionTheory.fst(43,15-43,78)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d.3))
      ;; def=PulseCore.IndirectionTheory.fst(19,37-43,56); use=PulseCore.IndirectionTheory.fst(43,15-43,78)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 Prims.nat))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d))
; Equation for PulseCore.IndirectionTheory.pack_pred
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(43,4-43,13); use=PulseCore.IndirectionTheory.fst(43,4-43,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4)
     (FStar.FunctionalExtensionality.on_domain
      U_zero
      (U_succ @u0)
      (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x3)
      (Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484 @x3 @u0 @x1 @x2)
      (Tm_abs_1abd60277e864826505399590ddc0c2a @x3 @u0 @x1 @x2 @x4)))
    :pattern ((PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.pack_pred))
  :named equation_PulseCore.IndirectionTheory.pack_pred))
; Equation for PulseCore.IndirectionTheory.predicate
;;; Fact-ids: Name PulseCore.IndirectionTheory.predicate; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,4-31,13); use=PulseCore.IndirectionTheory.fsti(31,4-31,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2)
     (FStar.FunctionalExtensionality.restricted_t
      (U_succ @u0)
      U_zero
      (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2)
      (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u0 @x1 @x2)))
    :pattern ((PulseCore.IndirectionTheory.predicate @u0 @x1 @x2))
    :qid equation_PulseCore.IndirectionTheory.predicate))
  :named equation_PulseCore.IndirectionTheory.predicate))
; Equation for PulseCore.IndirectionTheory.unpack_pred
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(40,4-40,15); use=PulseCore.IndirectionTheory.fst(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ @u0)
      U_zero
      (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2)
      (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u0 @x1 @x2)
      (Tm_abs_bdae226e4e2043d4d0e4cff5864d634a @u0 @x1 @x2 @x4 @x3)))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.unpack_pred))
  :named equation_PulseCore.IndirectionTheory.unpack_pred))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(43,4-43,13); use=PulseCore.IndirectionTheory.fst(43,4-43,13)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.pack_pred@tok @u0)
     (Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d @u0))
    :pattern ((PulseCore.IndirectionTheory.pack_pred@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.pack_pred))
  :named function_token_typing_PulseCore.IndirectionTheory.pack_pred))
; interpretation_Tm_abs_1abd60277e864826505399590ddc0c2a
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(44,32-44,73); use=PulseCore.IndirectionTheory.fst(44,32-44,73)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_1abd60277e864826505399590ddc0c2a @x1 @u2 @x3 @x4 @x5) @x0)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ @u2)
      U_zero
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u2) @x3) @x4) @x0)
      (Tm_abs_7dd8537695417bfd980a27ddb8ec4010 @u2 @x3 @x4 @x0)
      (Tm_abs_f074ac4fa64edd32db6f3242f364c722 @u2 @x3 @x4 @x0 @x5)))
    :pattern ((ApplyTT (Tm_abs_1abd60277e864826505399590ddc0c2a @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_1abd60277e864826505399590ddc0c2a))
  :named interpretation_Tm_abs_1abd60277e864826505399590ddc0c2a))
; interpretation_Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(117,56-117,72); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484 @x1 @u2 @x3 @x4) @x0)
     (FStar.FunctionalExtensionality.restricted_t
      (U_succ @u2)
      U_zero
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u2) @x3) @x4) @x0)
      (Tm_abs_7dd8537695417bfd980a27ddb8ec4010 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484))
  :named interpretation_Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484))
; interpretation_Tm_abs_7dd8537695417bfd980a27ddb8ec4010
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,53-31,57); use=PulseCore.IndirectionTheory.fst(44,32-44,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_7dd8537695417bfd980a27ddb8ec4010 @u1 @x2 @x3 @x4) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_7dd8537695417bfd980a27ddb8ec4010 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7dd8537695417bfd980a27ddb8ec4010))
  :named interpretation_Tm_abs_7dd8537695417bfd980a27ddb8ec4010))
; interpretation_Tm_abs_bdae226e4e2043d4d0e4cff5864d634a
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(41,54-41,84); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_bdae226e4e2043d4d0e4cff5864d634a @u1 @x2 @x3 @x4 @x5) @x0)
     (let ((@lb6 @x0))
      (let
        ((@lb7
          (Prims.op_LessThan (FStar.Ghost.reveal U_zero Prims.nat (Prims.Mkdtuple2_@_1 @lb6)) @x5)))
       (ite
        (= @lb7 (BoxBool true))
        (ApplyTT
         (ApplyTT @x4 (FStar.Ghost.reveal U_zero Prims.nat (Prims.Mkdtuple2_@_1 @lb6)))
         (Prims.Mkdtuple2_@_2 @lb6))
        Prims.l_False))))
    :pattern ((ApplyTT (Tm_abs_bdae226e4e2043d4d0e4cff5864d634a @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_bdae226e4e2043d4d0e4cff5864d634a))
  :named interpretation_Tm_abs_bdae226e4e2043d4d0e4cff5864d634a))
; interpretation_Tm_abs_ca06bc290d088d4d30821c54e8f5d170
;;; Fact-ids: Name PulseCore.IndirectionTheory.predicate; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(31,49-31,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u1 @x2 @x3) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_ca06bc290d088d4d30821c54e8f5d170))
  :named interpretation_Tm_abs_ca06bc290d088d4d30821c54e8f5d170))
; interpretation_Tm_abs_e8d4553c4e8f63b1502e441c41d2a371
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,53-31,57); use=PulseCore.IndirectionTheory.fst(44,32-44,40)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_e8d4553c4e8f63b1502e441c41d2a371 @u1 @x2 @x3 @x4) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_e8d4553c4e8f63b1502e441c41d2a371 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e8d4553c4e8f63b1502e441c41d2a371))
  :named interpretation_Tm_abs_e8d4553c4e8f63b1502e441c41d2a371))
; interpretation_Tm_abs_f074ac4fa64edd32db6f3242f364c722
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(44,50-44,73); use=PulseCore.IndirectionTheory.fst(44,50-44,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_f074ac4fa64edd32db6f3242f364c722 @u1 @x2 @x3 @x4 @x5) @x0)
     (ApplyTT
      @x5
      (Prims.Mkdtuple2
       U_zero
       (U_succ @u1)
       (FStar.Ghost.erased U_zero Prims.nat)
       (Tm_abs_110d9e25abb488e76870e07f303d5112 @u1 @x2 @x3)
       (FStar.Ghost.hide U_zero Prims.nat @x4)
       @x0)))
    :pattern ((ApplyTT (Tm_abs_f074ac4fa64edd32db6f3242f364c722 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_f074ac4fa64edd32db6f3242f364c722))
  :named interpretation_Tm_abs_f074ac4fa64edd32db6f3242f364c722))
; kinding_Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(44,9-44,22); use=PulseCore.IndirectionTheory.fst(44,2-44,8)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50 @x0 @u1 @x2 @x3) (Tm_type (U_succ @u1)))
    :pattern
     ((HasType (Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50 @x0 @u1 @x2 @x3) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50))
  :named kinding_Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50))
; kinding_Tm_arrow_5741e43135d30e8e713dc97e7e1d7796
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,2-44,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_5741e43135d30e8e713dc97e7e1d7796 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_5741e43135d30e8e713dc97e7e1d7796 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_5741e43135d30e8e713dc97e7e1d7796))
  :named kinding_Tm_arrow_5741e43135d30e8e713dc97e7e1d7796))
; kinding_Tm_arrow_5ef6573182c2e4611e0fd92827fce905
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_5ef6573182c2e4611e0fd92827fce905 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_5ef6573182c2e4611e0fd92827fce905 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_5ef6573182c2e4611e0fd92827fce905))
  :named kinding_Tm_arrow_5ef6573182c2e4611e0fd92827fce905))
; kinding_Tm_arrow_7e63683237f4285857806aa8f5855436
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(38,55-38,65); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_7e63683237f4285857806aa8f5855436 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_7e63683237f4285857806aa8f5855436 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7e63683237f4285857806aa8f5855436))
  :named kinding_Tm_arrow_7e63683237f4285857806aa8f5855436))
; kinding_Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5
;;; Fact-ids: Name PulseCore.IndirectionTheory.predicate; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,39-31,48); use=PulseCore.IndirectionTheory.fsti(31,39-31,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5 @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5 @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5))
  :named kinding_Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5))
; kinding_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(41,9-41,20); use=PulseCore.IndirectionTheory.fst(41,2-41,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225))
  :named kinding_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225))
; kinding_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,37-43,56); use=PulseCore.IndirectionTheory.fst(43,15-43,78)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d))
  :named kinding_Tm_arrow_ecfba6c9873d307e968d96eaefd33f8d))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(43,4-43,13); use=PulseCore.IndirectionTheory.fst(43,4-43,13)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fst(43,4-43,13); use=PulseCore.IndirectionTheory.fst(43,4-43,13)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u0) @x1) @x2) @x3)
        @x4)
       (PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.IndirectionTheory.pack_pred.1))
    :pattern ((PulseCore.IndirectionTheory.pack_pred@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.pack_pred))
  :named token_correspondence_PulseCore.IndirectionTheory.pack_pred))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(43,4-43,13); use=PulseCore.IndirectionTheory.fst(43,4-43,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2)))
     (HasType
      (PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4)
      (PulseCore.IndirectionTheory.pred_
       @u0
       @x1
       @x2
       @x3
       (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))))
    :pattern ((PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.pack_pred))
  :named typing_PulseCore.IndirectionTheory.pack_pred))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.predicate; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,4-31,13); use=PulseCore.IndirectionTheory.fsti(31,4-31,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1)))
     (HasType (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.IndirectionTheory.predicate @u0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheory.predicate))
  :named typing_PulseCore.IndirectionTheory.predicate))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(40,4-40,15); use=PulseCore.IndirectionTheory.fst(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType
       @x4
       (PulseCore.IndirectionTheory.pred_
        @u0
        @x1
        @x2
        @x3
        (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))))
     (HasType
      (PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4)
      (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2)))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.unpack_pred))
  :named typing_PulseCore.IndirectionTheory.unpack_pred))
; typing_Tm_abs_1abd60277e864826505399590ddc0c2a
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(44,32-44,73); use=PulseCore.IndirectionTheory.fst(44,32-44,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_1abd60277e864826505399590ddc0c2a @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_1eb4c9e44fc97168d31062e7d2c55f50 @x0 @u1 @x2 @x3))
    :pattern ((Tm_abs_1abd60277e864826505399590ddc0c2a @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_1abd60277e864826505399590ddc0c2a))
  :named typing_Tm_abs_1abd60277e864826505399590ddc0c2a))
; typing_Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(117,56-117,72); use=PulseCore.IndirectionTheory.fst(44,32-44,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484 @x0 @u1 @x2 @x3)
     (Tm_arrow_49f3eeb3aca9d9dc40abeb4c129a9c69 @x0 @u1))
    :pattern ((Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484))
  :named typing_Tm_abs_55f5bc3ebf43947815dbcfb2a0a4e484))
; typing_Tm_abs_7dd8537695417bfd980a27ddb8ec4010
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,53-31,57); use=PulseCore.IndirectionTheory.fst(44,32-44,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7dd8537695417bfd980a27ddb8ec4010 @u0 @x1 @x2 @x3)
     (Tm_arrow_7e63683237f4285857806aa8f5855436 @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_7dd8537695417bfd980a27ddb8ec4010 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_7dd8537695417bfd980a27ddb8ec4010))
  :named typing_Tm_abs_7dd8537695417bfd980a27ddb8ec4010))
; typing_Tm_abs_bdae226e4e2043d4d0e4cff5864d634a
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(41,54-41,84); use=PulseCore.IndirectionTheory.fst(41,54-41,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_bdae226e4e2043d4d0e4cff5864d634a @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u0 @x1 @x2))
    :pattern ((Tm_abs_bdae226e4e2043d4d0e4cff5864d634a @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_bdae226e4e2043d4d0e4cff5864d634a))
  :named typing_Tm_abs_bdae226e4e2043d4d0e4cff5864d634a))
; typing_Tm_abs_ca06bc290d088d4d30821c54e8f5d170
;;; Fact-ids: Name PulseCore.IndirectionTheory.predicate; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(31,49-31,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u0 @x1 @x2)
     (Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5 @u0 @x1 @x2))
    :pattern ((Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u0 @x1 @x2))
    :qid typing_Tm_abs_ca06bc290d088d4d30821c54e8f5d170))
  :named typing_Tm_abs_ca06bc290d088d4d30821c54e8f5d170))
; typing_Tm_abs_e8d4553c4e8f63b1502e441c41d2a371
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(31,53-31,57); use=PulseCore.IndirectionTheory.fst(44,32-44,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e8d4553c4e8f63b1502e441c41d2a371 @u0 @x1 @x2 @x3)
     (Tm_arrow_5741e43135d30e8e713dc97e7e1d7796 @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_e8d4553c4e8f63b1502e441c41d2a371 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_e8d4553c4e8f63b1502e441c41d2a371))
  :named typing_Tm_abs_e8d4553c4e8f63b1502e441c41d2a371))
; typing_Tm_abs_f074ac4fa64edd32db6f3242f364c722
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(44,50-44,73); use=PulseCore.IndirectionTheory.fst(44,50-44,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_f074ac4fa64edd32db6f3242f364c722 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_5ef6573182c2e4611e0fd92827fce905 @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_f074ac4fa64edd32db6f3242f364c722 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_f074ac4fa64edd32db6f3242f364c722))
  :named typing_Tm_abs_f074ac4fa64edd32db6f3242f364c722))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
  :named @kick_partial_app_71f5022234c7124b78ee03dc6aec2261))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_8483fa628e9bc2f10c75cdc78d21f4c7))
  :named @kick_partial_app_8483fa628e9bc2f10c75cdc78d21f4c7))
; Encoding query formula : forall (f: (_: Type -> Type))
;   (ff: PulseCore.IndirectionTheory.functor f)
;   (n: Prims.nat)
;   (x: PulseCore.IndirectionTheory.pred' ff n (PulseCore.IndirectionTheory.k' ff)).
;   (* - Could not prove post-condition *)
;   forall (m: Prims.nat{m < n}).
;     (* - Could not prove post-condition *)
;     forall (x: PulseCore.IndirectionTheory.k' ff m).
;       (* - Could not prove post-condition *)
;       PulseCore.IndirectionTheory.pack_pred n (PulseCore.IndirectionTheory.unpack_pred n x) m x ==
;       x m x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pack_unpack_pred’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a a))
       (HasType @x1 (PulseCore.IndirectionTheory.functor a @x0))
       (HasType @x2 Prims.nat)
       (HasType
        @x3
        (PulseCore.IndirectionTheory.pred_ a @x0 @x1 @x2 (PulseCore.IndirectionTheory.k_ a @x0 @x1))))
      ;; def=PulseCore.IndirectionTheory.fst(47,2-48,61); use=PulseCore.IndirectionTheory.fst(47,2-48,61)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
         ;; def=PulseCore.IndirectionTheory.fst(48,4-48,61); use=PulseCore.IndirectionTheory.fst(48,4-48,61)
         (forall ((@x5 Term))
          (! (implies
            (HasType
             @x5
             (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok a) @x0) @x1) @x4))
            ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(48,59-48,61)
            (or
             label_1
             ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(48,59-48,61)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok a) @x0) @x1)
                  @x2)
                 (PulseCore.IndirectionTheory.unpack_pred a @x0 @x1 @x2 @x3))
                @x4)
               @x5)
              (ApplyTT (ApplyTT @x3 @x4) @x5))))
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

; QUERY ID: (PulseCore.IndirectionTheory.pack_unpack_pred, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.dfst (Universe Universe Term Term Term) Term)
(declare-fun Prims.__proj__Mkdtuple2__item___1 (Universe Universe Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.approx (Universe Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.approx@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.level (Universe Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.unpack_pred@tok (Universe) Term)
(declare-fun Tm_abs_30fc55a790b3f6a237bd353c96838bef (Universe Term Term Term) Term)
(declare-fun Tm_abs_7954fabe7ad8ce9534187762a21a3e20 (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_7dacceec9b80a4b562f73f58324a3336 (Universe Term Term) Term)
; _: predicate ff -> Type
(declare-fun Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b (Universe Term Term) Term)
; n: nat -> x: pred' ff n (k' ff) -> predicate ff
(declare-fun Tm_arrow_a977f197c56201216f9b5e7f83108c59 (Universe) Term)
; n: nat -> restricted_t (predicate ff) (fun _ -> predicate ff)
(declare-fun Tm_arrow_d3256a374f3ff08c929d9538f73b5e04 (Universe) Term)
; p: predicate ff -> predicate ff
(declare-fun Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_349b5816b781cbfc79fb9c0b542f9c78))
  :named @kick_partial_app_349b5816b781cbfc79fb9c0b542f9c78))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_8bbfbe4b841d0d80df547b58db0024a3))
  :named @kick_partial_app_8bbfbe4b841d0d80df547b58db0024a3))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.level; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_d3d1605125fcdc80c695b8f01f070b94))
  :named @kick_partial_app_d3d1605125fcdc80c695b8f01f070b94))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_d8137c22db2e6f289a209b8cd21e667e))
  :named @kick_partial_app_d8137c22db2e6f289a209b8cd21e667e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_defef4b2fc48f01eee463ae3c4186aae))
  :named @kick_partial_app_defef4b2fc48f01eee463ae3c4186aae))
; interpretation_Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(36,46-36,58); use=PulseCore.IndirectionTheory.fsti(36,46-36,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(36,46-36,58); use=PulseCore.IndirectionTheory.fsti(36,46-36,62)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.IndirectionTheory.predicate @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) (Tm_type (U_succ @u1))))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b))
; interpretation_Tm_arrow_a977f197c56201216f9b5e7f83108c59
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,37-40,64); use=PulseCore.IndirectionTheory.fst(40,17-40,80)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a977f197c56201216f9b5e7f83108c59 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(19,37-40,64); use=PulseCore.IndirectionTheory.fst(40,17-40,80)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 Prims.nat)
          (HasType
           @x5
           (PulseCore.IndirectionTheory.pred_
            @u1
            @x2
            @x3
            @x4
            (PulseCore.IndirectionTheory.k_ @u1 @x2 @x3))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.IndirectionTheory.predicate @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_a977f197c56201216f9b5e7f83108c59.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fst(19,37-40,64); use=PulseCore.IndirectionTheory.fst(40,17-40,80)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_a977f197c56201216f9b5e7f83108c59.2))
      ;; def=PulseCore.IndirectionTheory.fst(19,37-40,64); use=PulseCore.IndirectionTheory.fst(40,17-40,80)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_a977f197c56201216f9b5e7f83108c59.3))
      ;; def=PulseCore.IndirectionTheory.fst(19,37-40,64); use=PulseCore.IndirectionTheory.fst(40,17-40,80)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 Prims.nat))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_a977f197c56201216f9b5e7f83108c59.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a977f197c56201216f9b5e7f83108c59 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_a977f197c56201216f9b5e7f83108c59))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_a977f197c56201216f9b5e7f83108c59))
; interpretation_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,18-36,41); use=PulseCore.IndirectionTheory.fsti(36,12-36,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d3256a374f3ff08c929d9538f73b5e04 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(23,18-36,41); use=PulseCore.IndirectionTheory.fsti(36,12-36,62)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 Prims.nat))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (FStar.FunctionalExtensionality.restricted_t
           (U_succ @u1)
           (U_succ @u1)
           (PulseCore.IndirectionTheory.predicate @u1 @x2 @x3)
           (Tm_abs_7dacceec9b80a4b562f73f58324a3336 @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(23,18-36,41); use=PulseCore.IndirectionTheory.fsti(36,12-36,62)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04.2))
      ;; def=PulseCore.IndirectionTheory.fsti(23,18-36,41); use=PulseCore.IndirectionTheory.fsti(36,12-36,62)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d3256a374f3ff08c929d9538f73b5e04 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04))
; interpretation_Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(37,9-37,23); use=PulseCore.IndirectionTheory.fsti(37,2-37,8)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(37,9-37,23); use=PulseCore.IndirectionTheory.fsti(37,2-37,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.IndirectionTheory.predicate @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) (PulseCore.IndirectionTheory.predicate @u1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d))
; Equation for FStar.Pervasives.dfst
;;; Fact-ids: Name FStar.Pervasives.dfst; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(589,4-589,8); use=FStar.Pervasives.fsti(589,4-589,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4)
     (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.dfst))
  :named equation_FStar.Pervasives.dfst))
; Equation for PulseCore.IndirectionTheory.approx
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(36,4-36,10); use=PulseCore.IndirectionTheory.fsti(36,4-36,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ @u0)
      (U_succ @u0)
      (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2)
      (Tm_abs_7dacceec9b80a4b562f73f58324a3336 @u0 @x1 @x2)
      (Tm_abs_30fc55a790b3f6a237bd353c96838bef @u0 @x1 @x2 @x3)))
    :pattern ((PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.IndirectionTheory.approx))
  :named equation_PulseCore.IndirectionTheory.approx))
; Equation for PulseCore.IndirectionTheory.level
;;; Fact-ids: Name PulseCore.IndirectionTheory.level; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(50,4-50,9); use=PulseCore.IndirectionTheory.fst(50,4-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.IndirectionTheory.level @u0 @x1 @x2 @x3)
     (FStar.Ghost.reveal
      U_zero
      Prims.nat
      (FStar.Pervasives.dfst
       U_zero
       (U_succ @u0)
       (FStar.Ghost.erased U_zero Prims.nat)
       (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)
       @x3)))
    :pattern ((PulseCore.IndirectionTheory.level @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.IndirectionTheory.level))
  :named equation_PulseCore.IndirectionTheory.level))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(36,4-36,10); use=PulseCore.IndirectionTheory.fsti(36,4-36,10)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.approx@tok @u0)
     (Tm_arrow_d3256a374f3ff08c929d9538f73b5e04 @u0))
    :pattern ((PulseCore.IndirectionTheory.approx@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.approx))
  :named function_token_typing_PulseCore.IndirectionTheory.approx))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(40,4-40,15); use=PulseCore.IndirectionTheory.fst(40,4-40,15)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.unpack_pred@tok @u0)
     (Tm_arrow_a977f197c56201216f9b5e7f83108c59 @u0))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.unpack_pred))
  :named function_token_typing_PulseCore.IndirectionTheory.unpack_pred))
; interpretation_Tm_abs_30fc55a790b3f6a237bd353c96838bef
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(38,4-38,74); use=PulseCore.IndirectionTheory.fsti(38,4-38,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_30fc55a790b3f6a237bd353c96838bef @u1 @x2 @x3 @x4) @x0)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ @u1)
      U_zero
      (PulseCore.IndirectionTheory.knot_t @u1 @x2 @x3)
      (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u1 @x2 @x3)
      (Tm_abs_7954fabe7ad8ce9534187762a21a3e20 @u1 @x2 @x3 @x0 @x4)))
    :pattern ((ApplyTT (Tm_abs_30fc55a790b3f6a237bd353c96838bef @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_30fc55a790b3f6a237bd353c96838bef))
  :named interpretation_Tm_abs_30fc55a790b3f6a237bd353c96838bef))
; interpretation_Tm_abs_7954fabe7ad8ce9534187762a21a3e20
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(38,39-38,74); use=PulseCore.IndirectionTheory.fsti(38,39-38,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_7954fabe7ad8ce9534187762a21a3e20 @u1 @x2 @x3 @x4 @x5) @x0)
     (let
       ((@lb6 (Prims.op_GreaterThanOrEqual (PulseCore.IndirectionTheory.level @u1 @x2 @x3 @x0) @x5)))
      (ite (= @lb6 (BoxBool true)) Prims.l_False (ApplyTT @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_7954fabe7ad8ce9534187762a21a3e20 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_7954fabe7ad8ce9534187762a21a3e20))
  :named interpretation_Tm_abs_7954fabe7ad8ce9534187762a21a3e20))
; interpretation_Tm_abs_7dacceec9b80a4b562f73f58324a3336
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(36,59-36,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_7dacceec9b80a4b562f73f58324a3336 @u1 @x2 @x3) @x0)
     (PulseCore.IndirectionTheory.predicate @u1 @x2 @x3))
    :pattern ((ApplyTT (Tm_abs_7dacceec9b80a4b562f73f58324a3336 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_7dacceec9b80a4b562f73f58324a3336))
  :named interpretation_Tm_abs_7dacceec9b80a4b562f73f58324a3336))
; kinding_Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(36,46-36,58); use=PulseCore.IndirectionTheory.fsti(36,46-36,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b @u0 @x1 @x2)
     (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b @u0 @x1 @x2)
       (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b))
  :named kinding_Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b))
; kinding_Tm_arrow_a977f197c56201216f9b5e7f83108c59
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,37-40,64); use=PulseCore.IndirectionTheory.fst(40,17-40,80)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a977f197c56201216f9b5e7f83108c59 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_a977f197c56201216f9b5e7f83108c59 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_a977f197c56201216f9b5e7f83108c59))
  :named kinding_Tm_arrow_a977f197c56201216f9b5e7f83108c59))
; kinding_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,18-36,41); use=PulseCore.IndirectionTheory.fsti(36,12-36,62)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d3256a374f3ff08c929d9538f73b5e04 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_d3256a374f3ff08c929d9538f73b5e04 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04))
  :named kinding_Tm_arrow_d3256a374f3ff08c929d9538f73b5e04))
; kinding_Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(37,9-37,23); use=PulseCore.IndirectionTheory.fsti(37,2-37,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d))
  :named kinding_Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d))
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
; Projector equation
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___1; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,16-472,18); use=Prims.fst(472,16-472,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4) (Prims.Mkdtuple2_@_1 @x4))
    :pattern ((Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Prims.Mkdtuple2_@_1))
  :named proj_equation_Prims.Mkdtuple2_@_1))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(36,4-36,10); use=PulseCore.IndirectionTheory.fsti(36,4-36,10)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fsti(36,4-36,10); use=PulseCore.IndirectionTheory.fsti(36,4-36,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.approx@tok @u0) @x1) @x2) @x3)
       (PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.approx@tok @u0) @x1) @x2) @x3))
      :pattern ((PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3))
      :qid token_correspondence_PulseCore.IndirectionTheory.approx.1))
    :pattern ((PulseCore.IndirectionTheory.approx@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.approx))
  :named token_correspondence_PulseCore.IndirectionTheory.approx))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(40,4-40,15); use=PulseCore.IndirectionTheory.fst(40,4-40,15)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fst(40,4-40,15); use=PulseCore.IndirectionTheory.fst(40,4-40,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u0) @x1) @x2) @x3)
        @x4)
       (PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.IndirectionTheory.unpack_pred.1))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.unpack_pred))
  :named token_correspondence_PulseCore.IndirectionTheory.unpack_pred))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.dfst; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(589,4-589,8); use=FStar.Pervasives.fsti(589,4-589,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.dfst))
  :named typing_FStar.Pervasives.dfst))
; free var typing
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___1; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,16-472,18); use=Prims.fst(472,16-472,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.__proj__Mkdtuple2__item___1))
  :named typing_Prims.__proj__Mkdtuple2__item___1))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(36,4-36,10); use=PulseCore.IndirectionTheory.fsti(36,4-36,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 Prims.nat))
     (HasType
      (PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3)
      (FStar.FunctionalExtensionality.restricted_t
       (U_succ @u0)
       (U_succ @u0)
       (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2)
       (Tm_abs_7dacceec9b80a4b562f73f58324a3336 @u0 @x1 @x2))))
    :pattern ((PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.IndirectionTheory.approx))
  :named typing_PulseCore.IndirectionTheory.approx))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.level; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(50,4-50,9); use=PulseCore.IndirectionTheory.fst(50,4-50,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2)))
     (HasType (PulseCore.IndirectionTheory.level @u0 @x1 @x2 @x3) Prims.nat))
    :pattern ((PulseCore.IndirectionTheory.level @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.IndirectionTheory.level))
  :named typing_PulseCore.IndirectionTheory.level))
; typing_Tm_abs_30fc55a790b3f6a237bd353c96838bef
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(38,4-38,74); use=PulseCore.IndirectionTheory.fsti(38,4-38,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_30fc55a790b3f6a237bd353c96838bef @u0 @x1 @x2 @x3)
     (Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d @u0 @x1 @x2))
    :pattern ((Tm_abs_30fc55a790b3f6a237bd353c96838bef @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_30fc55a790b3f6a237bd353c96838bef))
  :named typing_Tm_abs_30fc55a790b3f6a237bd353c96838bef))
; typing_Tm_abs_7954fabe7ad8ce9534187762a21a3e20
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(38,39-38,74); use=PulseCore.IndirectionTheory.fsti(38,39-38,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_7954fabe7ad8ce9534187762a21a3e20 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u0 @x1 @x2))
    :pattern ((Tm_abs_7954fabe7ad8ce9534187762a21a3e20 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_7954fabe7ad8ce9534187762a21a3e20))
  :named typing_Tm_abs_7954fabe7ad8ce9534187762a21a3e20))
; typing_Tm_abs_7dacceec9b80a4b562f73f58324a3336
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(36,59-36,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_7dacceec9b80a4b562f73f58324a3336 @u0 @x1 @x2)
     (Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b @u0 @x1 @x2))
    :pattern ((Tm_abs_7dacceec9b80a4b562f73f58324a3336 @u0 @x1 @x2))
    :qid typing_Tm_abs_7dacceec9b80a4b562f73f58324a3336))
  :named typing_Tm_abs_7dacceec9b80a4b562f73f58324a3336))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_92b09f5b10cdf3bbd3ed881577435d72))
  :named @kick_partial_app_92b09f5b10cdf3bbd3ed881577435d72))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.approx@tok @u0) @x1) @x2) @x3))
    :pattern ((PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_e6828a2ed230499a40b4377debc0d624))
  :named @kick_partial_app_e6828a2ed230499a40b4377debc0d624))
; Encoding query formula : forall (f: (_: Type -> Type))
;   (ff: PulseCore.IndirectionTheory.functor f)
;   (n: Prims.nat)
;   (x: PulseCore.IndirectionTheory.predicate ff).
;   (* - Could not prove post-condition *)
;   forall (_: PulseCore.IndirectionTheory.knot_t ff).
;     (* - Could not prove post-condition *)
;     PulseCore.IndirectionTheory.unpack_pred n (PulseCore.IndirectionTheory.pack_pred n x) _ ==
;     PulseCore.IndirectionTheory.approx n x _
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unpack_pack_pred’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a a))
       (HasType @x1 (PulseCore.IndirectionTheory.functor a @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 (PulseCore.IndirectionTheory.predicate a @x0 @x1)))
      ;; def=PulseCore.IndirectionTheory.fst(55,2-55,66); use=PulseCore.IndirectionTheory.fst(55,2-55,66)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.IndirectionTheory.knot_t a @x0 @x1))
         ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(55,64-55,66)
         (or
          label_1
          ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(55,64-55,66)
          (=
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok a) @x0) @x1)
              @x2)
             (PulseCore.IndirectionTheory.pack_pred a @x0 @x1 @x2 @x3))
            @x4)
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.approx@tok a) @x0) @x1) @x2)
             @x3)
            @x4))))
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

; QUERY ID: (PulseCore.IndirectionTheory.unpack_pack_pred, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.dsnd (Universe Universe Term Term Term) Term)
(declare-fun Prims.__proj__Mkdtuple2__item___2 (Universe Universe Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.compose@tok (Universe Universe Universe) Term)
(declare-fun PulseCore.IndirectionTheory.id@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.k__fold (Universe Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.k__unfold (Universe Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.pack (Universe Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.pack_unpack_pred (Universe Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.pack_unpack_pred@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.unpack (Universe Term Term Term) Term)
; restricted_t a (fun _ -> a)
(declare-fun Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 (Universe) Term)
; f: (_: b -> c) -> g: (_: a -> b) -> restricted_t a (fun _ -> c)
(declare-fun Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74 (Universe Universe Universe) Term)
; ff: functor f -> x: pred' ff n (k' ff) -> squash (pack_pred n (unpack_pred n x) == x)
(declare-fun Tm_arrow_7a51ad5574c52688882ea1a69c234874 (Universe) Term)
; projectee: functor f -> _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc (Universe) Term)
(declare-fun Tm_refine_a91d08a09477ee035183e775102ab0a9 (Universe Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_023aa0f24cd3a3cf2a4451511266b1fc))
  :named @kick_partial_app_023aa0f24cd3a3cf2a4451511266b1fc))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap_id; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_2dcd6c8687acb13816c7df263a0af3be))
  :named @kick_partial_app_2dcd6c8687acb13816c7df263a0af3be))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap_id; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_4c748f76e1fb49bc5bd1516ea4bab653))
  :named @kick_partial_app_4c748f76e1fb49bc5bd1516ea4bab653))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_8aa7a9784707a374718ce131d78f9d9e))
  :named @kick_partial_app_8aa7a9784707a374718ce131d78f9d9e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap_comp; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_c6fb843b0260daeb4394896bf92cf097))
  :named @kick_partial_app_c6fb843b0260daeb4394896bf92cf097))
; interpretation_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,37-111,72); use=PulseCore.IndirectionTheory.fsti(21,8-21,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 @u1))
     (and
      ;; def=FStar.FunctionalExtensionality.fsti(111,37-111,72); use=PulseCore.IndirectionTheory.fsti(21,8-21,18)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType
          (ApplyTT @x0 @x2)
          (FStar.FunctionalExtensionality.restricted_t
           @u1
           @u1
           @x2
           (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x2 @u1))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6))
; interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,13-20,20); use=PulseCore.IndirectionTheory.fsti(20,24-20,41)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74 @u1 @u2 @u3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(20,13-20,20); use=PulseCore.IndirectionTheory.fsti(20,24-20,41)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x5 @x6 @u2 @u3))
          (HasType @x8 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)
          (FStar.FunctionalExtensionality.restricted_t
           @u1
           @u3
           @x4
           (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x4 @u3 @u1 @x6))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(20,13-20,20); use=PulseCore.IndirectionTheory.fsti(20,24-20,41)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74.2))
      ;; def=PulseCore.IndirectionTheory.fsti(20,13-20,20); use=PulseCore.IndirectionTheory.fsti(20,24-20,41)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74.3))
      ;; def=PulseCore.IndirectionTheory.fsti(20,13-20,20); use=PulseCore.IndirectionTheory.fsti(20,24-20,41)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74.4))
      ;; def=PulseCore.IndirectionTheory.fsti(20,13-20,20); use=PulseCore.IndirectionTheory.fsti(20,24-20,41)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x5 @x6 @u2 @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74 @u1 @u2 @u3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74))
; interpretation_Tm_arrow_7a51ad5574c52688882ea1a69c234874
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,37-46,69); use=PulseCore.IndirectionTheory.fst(46,22-47,7)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7a51ad5574c52688882ea1a69c234874 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(19,37-46,69); use=PulseCore.IndirectionTheory.fst(46,22-47,7)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 Prims.nat)
          (HasType
           @x5
           (PulseCore.IndirectionTheory.pred_
            @u1
            @x2
            @x3
            @x4
            (PulseCore.IndirectionTheory.k_ @u1 @x2 @x3))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u1 @x2 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7a51ad5574c52688882ea1a69c234874.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fst(19,37-46,69); use=PulseCore.IndirectionTheory.fst(46,22-47,7)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7a51ad5574c52688882ea1a69c234874.2))
      ;; def=PulseCore.IndirectionTheory.fst(19,37-46,69); use=PulseCore.IndirectionTheory.fst(46,22-47,7)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7a51ad5574c52688882ea1a69c234874.3))
      ;; def=PulseCore.IndirectionTheory.fst(19,37-46,69); use=PulseCore.IndirectionTheory.fst(46,22-47,7)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
          (HasType @x4 Prims.nat))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7a51ad5574c52688882ea1a69c234874.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7a51ad5574c52688882ea1a69c234874 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7a51ad5574c52688882ea1a69c234874))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_7a51ad5574c52688882ea1a69c234874))
; interpretation_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc
;;; Fact-ids: Name PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(23,6-24,53)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(23,6-24,53)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
          (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc.1))
      (IsTotFun @x0)
      ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(23,6-24,53)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc))
; Equation for FStar.Pervasives.dsnd
;;; Fact-ids: Name FStar.Pervasives.dsnd; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(593,4-593,8); use=FStar.Pervasives.fsti(593,4-593,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4)
     (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.dsnd))
  :named equation_FStar.Pervasives.dsnd))
; Equation for PulseCore.IndirectionTheory.k'_fold
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'_fold; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(35,4-35,11); use=PulseCore.IndirectionTheory.fst(35,4-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.IndirectionTheory.k__fold @u0 @x1 @x2 @x3 @x4) @x4)
    :pattern ((PulseCore.IndirectionTheory.k__fold @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.k__fold))
  :named equation_PulseCore.IndirectionTheory.k__fold))
; Equation for PulseCore.IndirectionTheory.k'_unfold
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'_unfold; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(32,4-32,13); use=PulseCore.IndirectionTheory.fst(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.IndirectionTheory.k__unfold @u0 @x1 @x2 @x3 @x4) @x4)
    :pattern ((PulseCore.IndirectionTheory.k__unfold @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.k__unfold))
  :named equation_PulseCore.IndirectionTheory.k__unfold))
; Equation for PulseCore.IndirectionTheory.pack
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(51,4-51,8); use=PulseCore.IndirectionTheory.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pack @u0 @x1 @x2 @x3 @x4)
     (Prims.Mkdtuple2
      U_zero
      (U_succ @u0)
      (FStar.Ghost.erased U_zero Prims.nat)
      (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)
      @x3
      (PulseCore.IndirectionTheory.k__fold
       @u0
       @x1
       @x2
       @x3
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1)
            @x2)
           (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2))
          (PulseCore.IndirectionTheory.pred_
           @u0
           @x1
           @x2
           (FStar.Ghost.reveal U_zero Prims.nat @x3)
           (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)))
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u0) @x1) @x2)
          (FStar.Ghost.reveal U_zero Prims.nat @x3)))
        @x4))))
    :pattern ((PulseCore.IndirectionTheory.pack @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.pack))
  :named equation_PulseCore.IndirectionTheory.pack))
; Equation for PulseCore.IndirectionTheory.pack_unpack_pred
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(46,4-46,20); use=PulseCore.IndirectionTheory.fst(46,4-46,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4) Tm_unit)
    :pattern ((PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.IndirectionTheory.pack_unpack_pred))
  :named equation_PulseCore.IndirectionTheory.pack_unpack_pred))
; Equation for PulseCore.IndirectionTheory.unpack
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(52,4-52,10); use=PulseCore.IndirectionTheory.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.IndirectionTheory.unpack @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1)
          @x2)
         (PulseCore.IndirectionTheory.pred_
          @u0
          @x1
          @x2
          (FStar.Ghost.reveal
           U_zero
           Prims.nat
           (Prims.__proj__Mkdtuple2__item___1
            U_zero
            (U_succ @u0)
            (FStar.Ghost.erased U_zero Prims.nat)
            (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)
            @x3))
          (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)))
        (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2))
       (ApplyTT
        (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u0) @x1) @x2)
        (FStar.Ghost.reveal
         U_zero
         Prims.nat
         (FStar.Pervasives.dfst
          U_zero
          (U_succ @u0)
          (FStar.Ghost.erased U_zero Prims.nat)
          (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)
          @x3))))
      (PulseCore.IndirectionTheory.k__unfold
       @u0
       @x1
       @x2
       (Prims.__proj__Mkdtuple2__item___1
        U_zero
        (U_succ @u0)
        (FStar.Ghost.erased U_zero Prims.nat)
        (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)
        @x3)
       (FStar.Pervasives.dsnd
        U_zero
        (U_succ @u0)
        (FStar.Ghost.erased U_zero Prims.nat)
        (Tm_abs_110d9e25abb488e76870e07f303d5112 @u0 @x1 @x2)
        @x3))))
    :pattern ((PulseCore.IndirectionTheory.unpack @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.IndirectionTheory.unpack))
  :named equation_PulseCore.IndirectionTheory.unpack))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0)
     (Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc @u0))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap))
  :named function_token_typing_PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,4-20,11); use=PulseCore.IndirectionTheory.fsti(20,4-20,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.compose@tok @u0 @u1 @u2)
     (Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74 @u0 @u1 @u2))
    :pattern ((PulseCore.IndirectionTheory.compose@tok @u0 @u1 @u2))
    :qid function_token_typing_PulseCore.IndirectionTheory.compose))
  :named function_token_typing_PulseCore.IndirectionTheory.compose))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,4-21,6); use=PulseCore.IndirectionTheory.fsti(21,4-21,6)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.id@tok @u0)
     (Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 @u0))
    :pattern ((PulseCore.IndirectionTheory.id@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.id))
  :named function_token_typing_PulseCore.IndirectionTheory.id))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(46,4-46,20); use=PulseCore.IndirectionTheory.fst(46,4-46,20)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.pack_unpack_pred@tok @u0)
     (Tm_arrow_7a51ad5574c52688882ea1a69c234874 @u0))
    :pattern ((PulseCore.IndirectionTheory.pack_unpack_pred@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.pack_unpack_pred))
  :named function_token_typing_PulseCore.IndirectionTheory.pack_unpack_pred))
; haseq for Tm_refine_a91d08a09477ee035183e775102ab0a9
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(47,2-47,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a91d08a09477ee035183e775102ab0a9))
  :named haseqTm_refine_a91d08a09477ee035183e775102ab0a9))
; kinding_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,37-111,72); use=PulseCore.IndirectionTheory.fsti(21,8-21,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6))
  :named kinding_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6))
; kinding_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,13-20,20); use=PulseCore.IndirectionTheory.fsti(20,24-20,41)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74 @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74 @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74))
  :named kinding_Tm_arrow_545a5b65c9ecc8ce546ae3085a6b1b74))
; kinding_Tm_arrow_7a51ad5574c52688882ea1a69c234874
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(19,37-46,69); use=PulseCore.IndirectionTheory.fst(46,22-47,7)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7a51ad5574c52688882ea1a69c234874 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_7a51ad5574c52688882ea1a69c234874 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_7a51ad5574c52688882ea1a69c234874))
  :named kinding_Tm_arrow_7a51ad5574c52688882ea1a69c234874))
; kinding_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc
;;; Fact-ids: Name PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(23,6-24,53)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc))
  :named kinding_Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,25-472,27); use=Prims.fst(472,25-472,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4) (Prims.Mkdtuple2_@_2 @x4))
    :pattern ((Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Prims.Mkdtuple2_@_2))
  :named proj_equation_Prims.Mkdtuple2_@_2))
; Projector equation
;;; Fact-ids: Name PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (PulseCore.IndirectionTheory.Mkfunctor_@fmap @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid proj_equation_PulseCore.IndirectionTheory.Mkfunctor_@fmap))
  :named proj_equation_PulseCore.IndirectionTheory.Mkfunctor_@fmap))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(47,2-47,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(47,2-47,7)
      (=
       (PulseCore.IndirectionTheory.pack_pred
        @u2
        @x3
        @x4
        @x5
        (PulseCore.IndirectionTheory.unpack_pred @u2 @x3 @x4 @x5 @x6))
       @x6)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a91d08a09477ee035183e775102ab0a9))
  :named refinement_interpretation_Tm_refine_a91d08a09477ee035183e775102ab0a9))
; refinement kinding
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(47,2-47,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a91d08a09477ee035183e775102ab0a9))
  :named refinement_kinding_Tm_refine_a91d08a09477ee035183e775102ab0a9))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT
        (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1)
        @x2)
       (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
      :pattern
       ((ApplyTT
         (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1)
         @x2))
      :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap.1))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap))
  :named token_correspondence_PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.compose; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(20,4-20,11); use=PulseCore.IndirectionTheory.fsti(20,4-20,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fsti(20,4-20,11); use=PulseCore.IndirectionTheory.fsti(20,4-20,11)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.compose@tok @u0 @u1 @u2) @x3) @x4)
          @x5)
         @x6)
        @x7)
       (PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.compose@tok @u0 @u1 @u2) @x3) @x4)
           @x5)
          @x6)
         @x7))
      :pattern ((PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_PulseCore.IndirectionTheory.compose.1))
    :pattern ((PulseCore.IndirectionTheory.compose@tok @u0 @u1 @u2))
    :qid token_correspondence_PulseCore.IndirectionTheory.compose))
  :named token_correspondence_PulseCore.IndirectionTheory.compose))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,4-21,6); use=PulseCore.IndirectionTheory.fsti(21,4-21,6)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fsti(21,4-21,6); use=PulseCore.IndirectionTheory.fsti(21,4-21,6)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.IndirectionTheory.id@tok @u0) @x1)
       (PulseCore.IndirectionTheory.id @u0 @x1))
      :pattern ((ApplyTT (PulseCore.IndirectionTheory.id@tok @u0) @x1))
      :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
      :qid token_correspondence_PulseCore.IndirectionTheory.id.1))
    :pattern ((PulseCore.IndirectionTheory.id@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.id))
  :named token_correspondence_PulseCore.IndirectionTheory.id))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(46,4-46,20); use=PulseCore.IndirectionTheory.fst(46,4-46,20)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fst(46,4-46,20); use=PulseCore.IndirectionTheory.fst(46,4-46,20)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_unpack_pred@tok @u0) @x1) @x2)
         @x3)
        @x4)
       (PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_unpack_pred@tok @u0) @x1) @x2)
          @x3)
         @x4))
      :pattern ((PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.IndirectionTheory.pack_unpack_pred.1))
    :pattern ((PulseCore.IndirectionTheory.pack_unpack_pred@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.pack_unpack_pred))
  :named token_correspondence_PulseCore.IndirectionTheory.pack_unpack_pred))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.dsnd; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(593,4-593,8); use=FStar.Pervasives.fsti(593,4-593,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4)
      (ApplyTT @x3 (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.dsnd))
  :named typing_FStar.Pervasives.dsnd))
; free var typing
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,25-472,27); use=Prims.fst(472,25-472,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType
      (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4)
      (ApplyTT @x3 (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.__proj__Mkdtuple2__item___2))
  :named typing_Prims.__proj__Mkdtuple2__item___2))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1)))
     (HasType
      (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
      (Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 @u0 @x1)))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap))
  :named typing_PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'_fold; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(35,4-35,11); use=PulseCore.IndirectionTheory.fst(35,4-35,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType
       @x4
       (ApplyTT
        @x1
        (PulseCore.IndirectionTheory.pred_
         @u0
         @x1
         @x2
         (FStar.Ghost.reveal U_zero Prims.nat @x3)
         (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)))))
     (HasType
      (PulseCore.IndirectionTheory.k__fold @u0 @x1 @x2 @x3 @x4)
      (ApplyTT
       (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2)
       (FStar.Ghost.reveal U_zero Prims.nat @x3))))
    :pattern ((PulseCore.IndirectionTheory.k__fold @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.k__fold))
  :named typing_PulseCore.IndirectionTheory.k__fold))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.k'_unfold; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(32,4-32,13); use=PulseCore.IndirectionTheory.fst(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType
       @x4
       (ApplyTT
        (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2)
        (FStar.Ghost.reveal U_zero Prims.nat @x3))))
     (HasType
      (PulseCore.IndirectionTheory.k__unfold @u0 @x1 @x2 @x3 @x4)
      (ApplyTT
       @x1
       (PulseCore.IndirectionTheory.pred_
        @u0
        @x1
        @x2
        (FStar.Ghost.reveal U_zero Prims.nat @x3)
        (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)))))
    :pattern ((PulseCore.IndirectionTheory.k__unfold @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.k__unfold))
  :named typing_PulseCore.IndirectionTheory.k__unfold))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(51,4-51,8); use=PulseCore.IndirectionTheory.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x4 (ApplyTT @x1 (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2))))
     (HasType
      (PulseCore.IndirectionTheory.pack @u0 @x1 @x2 @x3 @x4)
      (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2)))
    :pattern ((PulseCore.IndirectionTheory.pack @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.pack))
  :named typing_PulseCore.IndirectionTheory.pack))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack_unpack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(46,4-46,20); use=PulseCore.IndirectionTheory.fst(46,4-46,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType
       @x4
       (PulseCore.IndirectionTheory.pred_
        @u0
        @x1
        @x2
        @x3
        (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))))
     (HasType
      (PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_a91d08a09477ee035183e775102ab0a9 @u0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.IndirectionTheory.pack_unpack_pred))
  :named typing_PulseCore.IndirectionTheory.pack_unpack_pred))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(52,4-52,10); use=PulseCore.IndirectionTheory.fst(52,4-52,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1))
      (HasType @x3 (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2)))
     (HasType
      (PulseCore.IndirectionTheory.unpack @u0 @x1 @x2 @x3)
      (ApplyTT @x1 (PulseCore.IndirectionTheory.predicate @u0 @x1 @x2))))
    :pattern ((PulseCore.IndirectionTheory.unpack @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.IndirectionTheory.unpack))
  :named typing_PulseCore.IndirectionTheory.unpack))
(push) ;; push{1
; universe local constant
(declare-fun uu___57 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.k_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.k_ @u0 @x1 @x2))
    :qid @kick_partial_app_9d38250ccb9ec1738fcf55060623c8d7))
  :named @kick_partial_app_9d38250ccb9ec1738fcf55060623c8d7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_aa955362a4ef38595eaaff6f51968f4a))
  :named @kick_partial_app_aa955362a4ef38595eaaff6f51968f4a))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_b6224464827b1d2c3ee3aa9005ad9a60))
  :named @kick_partial_app_b6224464827b1d2c3ee3aa9005ad9a60))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_cc8a4fd46d89dad391268db6b28ff3f2))
  :named @kick_partial_app_cc8a4fd46d89dad391268db6b28ff3f2))




(declare-fun Tm_refine_75a7153e286f195aba833e60c6271831 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(59,5-59,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_75a7153e286f195aba833e60c6271831 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_75a7153e286f195aba833e60c6271831 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_75a7153e286f195aba833e60c6271831))
  :named refinement_kinding_Tm_refine_75a7153e286f195aba833e60c6271831))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(59,5-59,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_75a7153e286f195aba833e60c6271831 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(59,5-59,14)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ @u2)
        (U_succ @u2)
        (U_succ @u2)
        (ApplyTT
         @x3
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
        (ApplyTT @x3 (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
        (ApplyTT
         @x3
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u2) @x3)
            @x4)
           (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
          (PulseCore.IndirectionTheory.pred_
           @u2
           @x3
           @x4
           (FStar.Ghost.reveal U_zero Prims.nat @x5)
           (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u2) @x3) @x4)
          (FStar.Ghost.reveal U_zero Prims.nat @x5)))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u2) @x3)
            @x4)
           (PulseCore.IndirectionTheory.pred_
            @u2
            @x3
            @x4
            (FStar.Ghost.reveal U_zero Prims.nat @x5)
            (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
          (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u2) @x3) @x4)
          (FStar.Ghost.reveal U_zero Prims.nat @x5))))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u2) @x3)
           @x4)
          (PulseCore.IndirectionTheory.pred_
           @u2
           @x3
           @x4
           (FStar.Ghost.reveal U_zero Prims.nat @x5)
           (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
        (PulseCore.IndirectionTheory.compose
         (U_succ @u2)
         (U_succ @u2)
         (U_succ @u2)
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))
         (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4)
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u2) @x3) @x4)
          (FStar.Ghost.reveal U_zero Prims.nat @x5))
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u2) @x3) @x4)
          (FStar.Ghost.reveal U_zero Prims.nat @x5)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_75a7153e286f195aba833e60c6271831 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_75a7153e286f195aba833e60c6271831))
  :named refinement_interpretation_Tm_refine_75a7153e286f195aba833e60c6271831))
; haseq for Tm_refine_75a7153e286f195aba833e60c6271831
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(59,5-59,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_75a7153e286f195aba833e60c6271831 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_75a7153e286f195aba833e60c6271831 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_75a7153e286f195aba833e60c6271831))
  :named haseqTm_refine_75a7153e286f195aba833e60c6271831))










; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (=
     (PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.compose@tok @u0 @u1 @u2) @x3) @x4)
        @x5)
       @x6)
      @x7))
    :pattern ((PulseCore.IndirectionTheory.compose @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_b3dce16bbfe1a6af6f61cc8981019726))
  :named @kick_partial_app_b3dce16bbfe1a6af6f61cc8981019726))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.id @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.id@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
    :qid @kick_partial_app_da364c53beaf3b08159eee0391c07d1f))
  :named @kick_partial_app_da364c53beaf3b08159eee0391c07d1f))




(declare-fun Tm_refine_c4d43eeb727996ea586a21d16da994ac (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c4d43eeb727996ea586a21d16da994ac @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c4d43eeb727996ea586a21d16da994ac @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c4d43eeb727996ea586a21d16da994ac))
  :named refinement_kinding_Tm_refine_c4d43eeb727996ea586a21d16da994ac))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c4d43eeb727996ea586a21d16da994ac @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (PulseCore.IndirectionTheory.compose@tok (U_succ @u2) (U_succ @u2) (U_succ @u2))
             (PulseCore.IndirectionTheory.pred_
              @u2
              @x3
              @x4
              (FStar.Ghost.reveal U_zero Prims.nat @x5)
              (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
            (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
           (PulseCore.IndirectionTheory.pred_
            @u2
            @x3
            @x4
            (FStar.Ghost.reveal U_zero Prims.nat @x5)
            (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
          (ApplyTT
           (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u2) @x3) @x4)
           (FStar.Ghost.reveal U_zero Prims.nat @x5)))
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u2) @x3) @x4)
          (FStar.Ghost.reveal U_zero Prims.nat @x5)))
        @x6)
       (ApplyTT
        (ApplyTT
         (PulseCore.IndirectionTheory.id@tok (U_succ @u2))
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c4d43eeb727996ea586a21d16da994ac @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c4d43eeb727996ea586a21d16da994ac))
  :named refinement_interpretation_Tm_refine_c4d43eeb727996ea586a21d16da994ac))
; haseq for Tm_refine_c4d43eeb727996ea586a21d16da994ac
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c4d43eeb727996ea586a21d16da994ac @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c4d43eeb727996ea586a21d16da994ac @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c4d43eeb727996ea586a21d16da994ac))
  :named haseqTm_refine_c4d43eeb727996ea586a21d16da994ac))
; x: pred' ff b (k' ff) -> squash (compose (pack_pred b) (unpack_pred b) x == id x)
(declare-fun Tm_arrow_013a9f3c98c539510721ef860735ab14 (Universe Term Term Term) Term)
; kinding_Tm_arrow_013a9f3c98c539510721ef860735ab14
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,52-40,64); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_013a9f3c98c539510721ef860735ab14 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_013a9f3c98c539510721ef860735ab14 @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_013a9f3c98c539510721ef860735ab14))
  :named kinding_Tm_arrow_013a9f3c98c539510721ef860735ab14))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,52-40,64); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_013a9f3c98c539510721ef860735ab14 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_013a9f3c98c539510721ef860735ab14 @u2 @x3 @x4 @x5)))
    :qid PulseCore.IndirectionTheory_pre_typing_Tm_arrow_013a9f3c98c539510721ef860735ab14))
  :named PulseCore.IndirectionTheory_pre_typing_Tm_arrow_013a9f3c98c539510721ef860735ab14))
; interpretation_Tm_arrow_013a9f3c98c539510721ef860735ab14
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,52-40,64); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_013a9f3c98c539510721ef860735ab14 @u1 @x2 @x3 @x4))
     (and
      ;; def=PulseCore.IndirectionTheory.fst(22,52-40,64); use=PulseCore.IndirectionTheory.fst(60,2-60,7)
      (forall ((@x5 Term))
       (! (implies
         (HasType
          @x5
          (PulseCore.IndirectionTheory.pred_
           @u1
           @x2
           @x3
           (FStar.Ghost.reveal U_zero Prims.nat @x4)
           (PulseCore.IndirectionTheory.k_ @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x5) (Tm_refine_c4d43eeb727996ea586a21d16da994ac @u1 @x2 @x3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_013a9f3c98c539510721ef860735ab14.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_013a9f3c98c539510721ef860735ab14 @u1 @x2 @x3 @x4)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_013a9f3c98c539510721ef860735ab14))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_013a9f3c98c539510721ef860735ab14))


(declare-fun Tm_refine_b29279f2f32f3f80973ba96071cca9a6 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b29279f2f32f3f80973ba96071cca9a6))
  :named refinement_kinding_Tm_refine_b29279f2f32f3f80973ba96071cca9a6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ @u2)
        (U_succ @u2)
        (U_succ @u2)
        (PulseCore.IndirectionTheory.pred_
         @u2
         @x3
         @x4
         (FStar.Ghost.reveal U_zero Prims.nat @x5)
         (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))
        (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4)
        (PulseCore.IndirectionTheory.pred_
         @u2
         @x3
         @x4
         (FStar.Ghost.reveal U_zero Prims.nat @x5)
         (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u2) @x3) @x4)
         (FStar.Ghost.reveal U_zero Prims.nat @x5))
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u2) @x3) @x4)
         (FStar.Ghost.reveal U_zero Prims.nat @x5)))
       (PulseCore.IndirectionTheory.id
        (U_succ @u2)
        (PulseCore.IndirectionTheory.pred_
         @u2
         @x3
         @x4
         (FStar.Ghost.reveal U_zero Prims.nat @x5)
         (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b29279f2f32f3f80973ba96071cca9a6))
  :named refinement_interpretation_Tm_refine_b29279f2f32f3f80973ba96071cca9a6))
; haseq for Tm_refine_b29279f2f32f3f80973ba96071cca9a6
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b29279f2f32f3f80973ba96071cca9a6))
  :named haseqTm_refine_b29279f2f32f3f80973ba96071cca9a6))




(declare-fun Tm_refine_6438677d674d7af23a69c99944664e60 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fst(61,5-61,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6438677d674d7af23a69c99944664e60 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6438677d674d7af23a69c99944664e60 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6438677d674d7af23a69c99944664e60))
  :named refinement_kinding_Tm_refine_6438677d674d7af23a69c99944664e60))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fst(61,5-61,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6438677d674d7af23a69c99944664e60 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fst(61,5-61,12)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u2) @x3)
           @x4)
          (PulseCore.IndirectionTheory.pred_
           @u2
           @x3
           @x4
           (FStar.Ghost.reveal U_zero Prims.nat @x5)
           (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
        (PulseCore.IndirectionTheory.id
         (U_succ @u2)
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))))
       (PulseCore.IndirectionTheory.id
        (U_succ @u2)
        (ApplyTT
         @x3
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          (FStar.Ghost.reveal U_zero Prims.nat @x5)
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6438677d674d7af23a69c99944664e60 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6438677d674d7af23a69c99944664e60))
  :named refinement_interpretation_Tm_refine_6438677d674d7af23a69c99944664e60))
; haseq for Tm_refine_6438677d674d7af23a69c99944664e60
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.IndirectionTheory.fst(61,5-61,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6438677d674d7af23a69c99944664e60 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6438677d674d7af23a69c99944664e60 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6438677d674d7af23a69c99944664e60))
  :named haseqTm_refine_6438677d674d7af23a69c99944664e60))




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_unpack_pred@tok @u0) @x1) @x2)
       @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.pack_unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_720599d95f5a92a235cd807440f4d670))
  :named @kick_partial_app_720599d95f5a92a235cd807440f4d670))



; Encoding query formula : forall (f: (_: Type -> Type))
;   (ff: PulseCore.IndirectionTheory.functor f)
;   (_: PulseCore.IndirectionTheory.knot_t ff).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.Ghost.erased Prims.nat) (b: PulseCore.IndirectionTheory.k' ff b).
;     _ == (| b, b |) ==>
;     (forall (b: f (PulseCore.IndirectionTheory.pred' ff b (PulseCore.IndirectionTheory.k' ff))).
;         PulseCore.IndirectionTheory.k'_unfold b == b ==>
;         (forall (b:
;             Prims.squash (PulseCore.IndirectionTheory.compose (ff.fmap (PulseCore.IndirectionTheory.pack_pred
;                           b))
;                   (ff.fmap (PulseCore.IndirectionTheory.unpack_pred b)) ==
;                 ff.fmap (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.pack_pred b
;                         )
;                       (PulseCore.IndirectionTheory.unpack_pred b))))
;             (any_result:
;             Prims.squash (PulseCore.IndirectionTheory.compose (ff.fmap (PulseCore.IndirectionTheory.pack_pred
;                           b))
;                   (ff.fmap (PulseCore.IndirectionTheory.unpack_pred b)) ==
;                 ff.fmap (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.pack_pred b
;                         )
;                       (PulseCore.IndirectionTheory.unpack_pred b)))).
;             (forall (x: PulseCore.IndirectionTheory.pred' ff b (PulseCore.IndirectionTheory.k' ff))
;                 (x: Prims.unit).
;                 PulseCore.IndirectionTheory.pack_pred b
;                   (PulseCore.IndirectionTheory.unpack_pred b x) ==
;                 x ==>
;                 PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.pack_pred b)
;                   (PulseCore.IndirectionTheory.unpack_pred b)
;                   x ==
;                 PulseCore.IndirectionTheory.id x) /\
;             (forall (return_val:
;                 (x: PulseCore.IndirectionTheory.pred' ff b (PulseCore.IndirectionTheory.k' ff)
;                     -> Prims.squash (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.pack_pred
;                                 b)
;                             (PulseCore.IndirectionTheory.unpack_pred b)
;                             x ==
;                           PulseCore.IndirectionTheory.id x))).
;                 return_val == PulseCore.IndirectionTheory.pack_unpack_pred ff ==>
;                 (forall (any_result:
;                     Prims.squash (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.pack_pred
;                               b)
;                           (PulseCore.IndirectionTheory.unpack_pred b) ==
;                         PulseCore.IndirectionTheory.id))
;                     (any_result:
;                     Prims.squash (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.pack_pred
;                               b)
;                           (PulseCore.IndirectionTheory.unpack_pred b) ==
;                         PulseCore.IndirectionTheory.id))
;                     (b:
;                     Prims.squash (ff.fmap PulseCore.IndirectionTheory.id ==
;                         PulseCore.IndirectionTheory.id))
;                     (any_result:
;                     Prims.squash (ff.fmap PulseCore.IndirectionTheory.id ==
;                         PulseCore.IndirectionTheory.id)).
;                     ff.fmap PulseCore.IndirectionTheory.id b == b /\
;                     (forall (pure_result: Prims.unit).
;                         ff.fmap PulseCore.IndirectionTheory.id b == b ==>
;                         PulseCore.IndirectionTheory.pack (PulseCore.IndirectionTheory.level _)
;                           (PulseCore.IndirectionTheory.unpack _) ==
;                         _)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pack_unpack’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a uu___57))
       (HasType @x1 (PulseCore.IndirectionTheory.functor uu___57 @x0))
       (HasType @x2 (PulseCore.IndirectionTheory.knot_t uu___57 @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Ghost.erased U_zero Prims.nat))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (ApplyTT
               (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.k_@tok uu___57) @x0) @x1)
               (FStar.Ghost.reveal U_zero Prims.nat @x3)))
             ;; def=PulseCore.IndirectionTheory.fst(57,23-57,33); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
             (=
              @x2
              (Prims.Mkdtuple2
               U_zero
               (U_succ uu___57)
               (FStar.Ghost.erased U_zero Prims.nat)
               (Tm_abs_110d9e25abb488e76870e07f303d5112 uu___57 @x0 @x1)
               @x3
               @x4)))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType
                 @x5
                 (ApplyTT
                  @x0
                  (PulseCore.IndirectionTheory.pred_
                   uu___57
                   @x0
                   @x1
                   (FStar.Ghost.reveal U_zero Prims.nat @x3)
                   (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1))))
                ;; def=PulseCore.IndirectionTheory.fst(58,6-58,21); use=PulseCore.IndirectionTheory.fst(58,6-58,21)
                (= (PulseCore.IndirectionTheory.k__unfold uu___57 @x0 @x1 @x3 @x4) @x5))
               ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Tm_refine_75a7153e286f195aba833e60c6271831 uu___57 @x0 @x1 @x3))
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 (Tm_refine_75a7153e286f195aba833e60c6271831 uu___57 @x0 @x1 @x3))
                     ;; def=Prims.fst(427,77-427,89); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                     (and
                      ;; def=PulseCore.IndirectionTheory.fst(60,58-60,79); use=PulseCore.IndirectionTheory.fst(60,58-60,79)
                      (forall ((@x8 Term) (@x9 Term))
                       (! (implies
                         (and
                          (HasType
                           @x8
                           (PulseCore.IndirectionTheory.pred_
                            uu___57
                            @x0
                            @x1
                            (FStar.Ghost.reveal U_zero Prims.nat @x3)
                            (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                          (HasType @x9 Prims.unit)
                          ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(60,59-60,75)
                          (=
                           (PulseCore.IndirectionTheory.pack_pred
                            uu___57
                            @x0
                            @x1
                            (FStar.Ghost.reveal U_zero Prims.nat @x3)
                            (PulseCore.IndirectionTheory.unpack_pred
                             uu___57
                             @x0
                             @x1
                             (FStar.Ghost.reveal U_zero Prims.nat @x3)
                             @x8))
                           @x8))
                         ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(60,58-60,79)
                         (or
                          label_1
                          ;; def=PulseCore.IndirectionTheory.fst(22,59-22,71); use=PulseCore.IndirectionTheory.fst(60,58-60,79)
                          (=
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (PulseCore.IndirectionTheory.compose@tok
                                  (U_succ uu___57)
                                  (U_succ uu___57)
                                  (U_succ uu___57))
                                 (PulseCore.IndirectionTheory.pred_
                                  uu___57
                                  @x0
                                  @x1
                                  (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                  (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                                (PulseCore.IndirectionTheory.predicate uu___57 @x0 @x1))
                               (PulseCore.IndirectionTheory.pred_
                                uu___57
                                @x0
                                @x1
                                (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok uu___57) @x0)
                                @x1)
                               (FStar.Ghost.reveal U_zero Prims.nat @x3)))
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok uu___57) @x0)
                               @x1)
                              (FStar.Ghost.reveal U_zero Prims.nat @x3)))
                            @x8)
                           (ApplyTT
                            (ApplyTT
                             (PulseCore.IndirectionTheory.id@tok (U_succ uu___57))
                             (PulseCore.IndirectionTheory.pred_
                              uu___57
                              @x0
                              @x1
                              (FStar.Ghost.reveal U_zero Prims.nat @x3)
                              (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                            @x8))))
                        :qid @query.6))
                      ;; def=Prims.fst(322,2-322,58); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType
                           @x8
                           (Tm_arrow_013a9f3c98c539510721ef860735ab14 uu___57 @x0 @x1 @x3))
                          ;; def=Prims.fst(322,26-322,41); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                          (=
                           @x8
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT (PulseCore.IndirectionTheory.pack_unpack_pred@tok uu___57) @x0)
                             @x1)
                            (FStar.Ghost.reveal U_zero Prims.nat @x3))))
                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType
                             @x9
                             (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 uu___57 @x0 @x1 @x3))
                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                            (forall ((@x10 Term))
                             (! (implies
                               (HasType
                                @x10
                                (Tm_refine_b29279f2f32f3f80973ba96071cca9a6 uu___57 @x0 @x1 @x3))
                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                               (forall ((@x11 Term))
                                (! (implies
                                  (HasType
                                   @x11
                                   (Tm_refine_6438677d674d7af23a69c99944664e60 uu___57 @x0 @x1 @x3))
                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(57,35-62,26)
                                  (forall ((@x12 Term))
                                   (! (implies
                                     (HasType
                                      @x12
                                      (Tm_refine_6438677d674d7af23a69c99944664e60
                                       uu___57
                                       @x0
                                       @x1
                                       @x3))
                                     ;; def=Prims.fst(409,29-409,97); use=PulseCore.IndirectionTheory.fst(62,2-62,8)
                                     (and
                                      ;; def=PulseCore.IndirectionTheory.fst(62,9-62,26); use=PulseCore.IndirectionTheory.fst(62,2-62,8)
                                      (or
                                       label_2
                                       ;; def=PulseCore.IndirectionTheory.fst(62,9-62,26); use=PulseCore.IndirectionTheory.fst(62,2-62,8)
                                       (=
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok
                                               uu___57)
                                              @x0)
                                             @x1)
                                            (PulseCore.IndirectionTheory.pred_
                                             uu___57
                                             @x0
                                             @x1
                                             (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                             (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                                           (PulseCore.IndirectionTheory.pred_
                                            uu___57
                                            @x0
                                            @x1
                                            (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                            (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                                          (PulseCore.IndirectionTheory.id
                                           (U_succ uu___57)
                                           (PulseCore.IndirectionTheory.pred_
                                            uu___57
                                            @x0
                                            @x1
                                            (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                            (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1))))
                                         @x5)
                                        @x5))
                                      ;; def=Prims.fst(409,36-409,97); use=PulseCore.IndirectionTheory.fst(62,2-62,8)
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (and
                                          (HasType @x13 Prims.unit)
                                          ;; def=PulseCore.IndirectionTheory.fst(62,9-62,26); use=PulseCore.IndirectionTheory.fst(62,2-62,8)
                                          (=
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok
                                                  uu___57)
                                                 @x0)
                                                @x1)
                                               (PulseCore.IndirectionTheory.pred_
                                                uu___57
                                                @x0
                                                @x1
                                                (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                                (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                                              (PulseCore.IndirectionTheory.pred_
                                               uu___57
                                               @x0
                                               @x1
                                               (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                               (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1)))
                                             (PulseCore.IndirectionTheory.id
                                              (U_succ uu___57)
                                              (PulseCore.IndirectionTheory.pred_
                                               uu___57
                                               @x0
                                               @x1
                                               (FStar.Ghost.reveal U_zero Prims.nat @x3)
                                               (PulseCore.IndirectionTheory.k_ uu___57 @x0 @x1))))
                                            @x5)
                                           @x5))
                                         ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.IndirectionTheory.fst(62,2-62,26)
                                         (or
                                          label_3
                                          ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.IndirectionTheory.fst(62,2-62,26)
                                          (=
                                           (PulseCore.IndirectionTheory.pack
                                            uu___57
                                            @x0
                                            @x1
                                            (FStar.Ghost.hide
                                             U_zero
                                             Prims.nat
                                             (PulseCore.IndirectionTheory.level uu___57 @x0 @x1 @x2))
                                            (PulseCore.IndirectionTheory.unpack uu___57 @x0 @x1 @x2))
                                           @x2)))
                                        :qid @query.12))))
                                    :qid @query.11)))
                                 :qid @query.10)))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7))))
                    :qid @query.5)))
                 :qid @query.4)))
              :qid @query.3)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.IndirectionTheory.pack_unpack, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.IndirectionTheory.fmap (Universe Term) Term)
(declare-fun PulseCore.IndirectionTheory.fmap@tok (Universe) Term)
(declare-fun Tm_abs_566ce572d2ceb3f89b5911518e90ee16 (Universe Term) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879 (Universe Term Term) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc (Term Term Universe Term) Term)
; {| projectee: functor f |} -> _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6 (Universe) Term)
; _: f a -> f b
(declare-fun Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04 (Term Term Term Universe) Term)
; {| projectee: functor f |} -> _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc (Universe Term) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16 (Universe Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pack_pred; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.approx@tok @u0) @x1) @x2) @x3))
    :pattern ((PulseCore.IndirectionTheory.approx @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_ca05ce283cc5aa08bacdb3b8015eb33f))
  :named @kick_partial_app_ca05ce283cc5aa08bacdb3b8015eb33f))
; interpretation_Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,23-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,23-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_type (U_succ @u1)))
         (HasType (ApplyTT @x0 @x4) (Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc @x2 @x4 @u1 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879 @u1 @x2 @x3)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879))
; interpretation_Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,32-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc @x1 @x2 @u3 @x4))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,32-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 @x1 @x2 @u3))
         (HasType (ApplyTT @x0 @x5) (Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04 @x4 @x1 @x2 @u3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc @x1 @x2 @u3 @x4)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc))
; interpretation_Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6 @u1))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6 @u1)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6))
; interpretation_Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,43-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04 @x1 @x2 @x3 @u4))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,43-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (ApplyTT @x1 @x2)) (HasType (ApplyTT @x0 @x5) (ApplyTT @x1 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04 @x1 @x2 @x3 @u4)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04))
; interpretation_Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc @u1 @x2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.IndirectionTheory.functor @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16 @u1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc @u1 @x2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc))
; interpretation_Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,12-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16 @u1 @x2))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(24,12-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_type (U_succ @u1)))
         (HasType (ApplyTT @x0 @x3) (Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879 @u1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16 @u1 @x2)))
    :qid PulseCore.IndirectionTheory_interpretation_Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16))
  :named PulseCore.IndirectionTheory_interpretation_Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16))
; Equation for PulseCore.IndirectionTheory.fmap
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (Tm_abs_566ce572d2ceb3f89b5911518e90ee16 @u0 @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid equation_PulseCore.IndirectionTheory.fmap))
  :named equation_PulseCore.IndirectionTheory.fmap))
; function token typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.IndirectionTheory.fmap@tok @u0)
     (Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6 @u0))
    :pattern ((PulseCore.IndirectionTheory.fmap@tok @u0))
    :qid function_token_typing_PulseCore.IndirectionTheory.fmap))
  :named function_token_typing_PulseCore.IndirectionTheory.fmap))
; interpretation_Tm_abs_566ce572d2ceb3f89b5911518e90ee16
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,0-28,1); use=PulseCore.IndirectionTheory.fsti(23,0-28,1)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_566ce572d2ceb3f89b5911518e90ee16 @u1 @x2) @x0)
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_566ce572d2ceb3f89b5911518e90ee16 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_566ce572d2ceb3f89b5911518e90ee16))
  :named interpretation_Tm_abs_566ce572d2ceb3f89b5911518e90ee16))
; kinding_Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,23-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879 @u0 @x1 @x2)
     (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879 @u0 @x1 @x2)
       (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879))
  :named kinding_Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879))
; kinding_Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,32-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (HasType (Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc @x0 @x1 @u2 @x3) (Tm_type (U_succ @u2)))
    :pattern
     ((HasType (Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc @x0 @x1 @u2 @x3) (Tm_type (U_succ @u2))))
    :qid kinding_Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc))
  :named kinding_Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc))
; kinding_Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6 @u0) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6 @u0) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6))
  :named kinding_Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6))
; kinding_Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,43-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04 @x0 @x1 @x2 @u3) (Tm_type (U_succ @u3)))
    :pattern
     ((HasType (Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04 @x0 @x1 @x2 @u3) (Tm_type (U_succ @u3))))
    :qid kinding_Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04))
  :named kinding_Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04))
; kinding_Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc @u0 @x1) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc @u0 @x1) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc))
  :named kinding_Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc))
; kinding_Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,12-24,53); use=PulseCore.IndirectionTheory.fsti(24,2-24,38)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16 @u0 @x1) (Tm_type (U_succ (U_succ @u0))))
    :pattern
     ((HasType (Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16 @u0 @x1) (Tm_type (U_succ (U_succ @u0)))))
    :qid kinding_Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16))
  :named kinding_Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1)
       (PulseCore.IndirectionTheory.fmap @u0 @x1))
      :pattern ((ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
      :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
      :qid token_correspondence_PulseCore.IndirectionTheory.fmap.1))
    :pattern ((PulseCore.IndirectionTheory.fmap@tok @u0))
    :qid token_correspondence_PulseCore.IndirectionTheory.fmap))
  :named token_correspondence_PulseCore.IndirectionTheory.fmap))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(24,2-24,6); use=PulseCore.IndirectionTheory.fsti(24,2-24,6)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
     (HasType
      (PulseCore.IndirectionTheory.fmap @u0 @x1)
      (Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc @u0 @x1)))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid typing_PulseCore.IndirectionTheory.fmap))
  :named typing_PulseCore.IndirectionTheory.fmap))
; typing_Tm_abs_566ce572d2ceb3f89b5911518e90ee16
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,0-28,1); use=PulseCore.IndirectionTheory.fsti(23,0-28,1)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_566ce572d2ceb3f89b5911518e90ee16 @u0 @x1)
     (Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc @u0 @x1))
    :pattern ((Tm_abs_566ce572d2ceb3f89b5911518e90ee16 @u0 @x1))
    :qid typing_Tm_abs_566ce572d2ceb3f89b5911518e90ee16))
  :named typing_Tm_abs_566ce572d2ceb3f89b5911518e90ee16))
(push) ;; push{1
; universe local constant
(declare-fun uu___140 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.unpack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_0c58f5b36e4e3611d9e5b63323a4607f))
  :named @kick_partial_app_0c58f5b36e4e3611d9e5b63323a4607f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_578e897a0ee1ab3e8fab2ac13832541d))
  :named @kick_partial_app_578e897a0ee1ab3e8fab2ac13832541d))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.IndirectionTheory.pack_pred @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_d0c673b014e0831b179c9e567defa2e8))
  :named @kick_partial_app_d0c673b014e0831b179c9e567defa2e8))




(declare-fun Tm_refine_5c58906237b76340f5e7c77f31938300 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(65,5-65,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5c58906237b76340f5e7c77f31938300 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5c58906237b76340f5e7c77f31938300 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5c58906237b76340f5e7c77f31938300))
  :named refinement_kinding_Tm_refine_5c58906237b76340f5e7c77f31938300))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(65,5-65,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c58906237b76340f5e7c77f31938300 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(65,5-65,14)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ @u2)
        (U_succ @u2)
        (U_succ @u2)
        (ApplyTT @x3 (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
        (ApplyTT
         @x3
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          @x5
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
        (ApplyTT @x3 (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u2) @x3)
            @x4)
           (PulseCore.IndirectionTheory.pred_
            @u2
            @x3
            @x4
            @x5
            (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
          (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u2) @x3) @x4) @x5))
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u2) @x3)
            @x4)
           (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
          (PulseCore.IndirectionTheory.pred_
           @u2
           @x3
           @x4
           @x5
           (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4)))
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u2) @x3) @x4) @x5)))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u2) @x3)
           @x4)
          (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
         (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4))
        (PulseCore.IndirectionTheory.compose
         (U_succ @u2)
         (U_succ @u2)
         (U_succ @u2)
         (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4)
         (PulseCore.IndirectionTheory.pred_
          @u2
          @x3
          @x4
          @x5
          (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))
         (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4)
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u2) @x3) @x4) @x5)
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u2) @x3) @x4) @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5c58906237b76340f5e7c77f31938300 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5c58906237b76340f5e7c77f31938300))
  :named refinement_interpretation_Tm_refine_5c58906237b76340f5e7c77f31938300))
; haseq for Tm_refine_5c58906237b76340f5e7c77f31938300
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.IndirectionTheory.fst(65,5-65,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5c58906237b76340f5e7c77f31938300 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5c58906237b76340f5e7c77f31938300 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5c58906237b76340f5e7c77f31938300))
  :named haseqTm_refine_5c58906237b76340f5e7c77f31938300))










(declare-fun Tm_refine_9301da5167bad3c527b4e37e18e8208f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(66,2-66,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9301da5167bad3c527b4e37e18e8208f @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9301da5167bad3c527b4e37e18e8208f @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9301da5167bad3c527b4e37e18e8208f))
  :named refinement_kinding_Tm_refine_9301da5167bad3c527b4e37e18e8208f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(66,2-66,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9301da5167bad3c527b4e37e18e8208f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(66,2-66,7)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ @u2)
        (U_succ @u2)
        (U_succ @u2)
        (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4)
        (PulseCore.IndirectionTheory.pred_
         @u2
         @x3
         @x4
         @x5
         (PulseCore.IndirectionTheory.k_ @u2 @x3 @x4))
        (PulseCore.IndirectionTheory.predicate @u2 @x3 @x4)
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok @u2) @x3) @x4) @x5)
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok @u2) @x3) @x4) @x5))
       (PulseCore.IndirectionTheory.approx @u2 @x3 @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9301da5167bad3c527b4e37e18e8208f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9301da5167bad3c527b4e37e18e8208f))
  :named refinement_interpretation_Tm_refine_9301da5167bad3c527b4e37e18e8208f))
; haseq for Tm_refine_9301da5167bad3c527b4e37e18e8208f
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(66,2-66,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9301da5167bad3c527b4e37e18e8208f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9301da5167bad3c527b4e37e18e8208f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9301da5167bad3c527b4e37e18e8208f))
  :named haseqTm_refine_9301da5167bad3c527b4e37e18e8208f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_80f801a5604f8c8e2bba2e1658373b2e))
  :named @kick_partial_app_80f801a5604f8c8e2bba2e1658373b2e))


; Encoding query formula : forall (f: (_: Type -> Type))
;   (ff: PulseCore.IndirectionTheory.functor f)
;   (n: Prims.nat)
;   (h: f (PulseCore.IndirectionTheory.predicate ff)).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheory.compose (ff.fmap (PulseCore.IndirectionTheory.unpack_pred
;                   n))
;           (ff.fmap (PulseCore.IndirectionTheory.pack_pred n)) ==
;         ff.fmap (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.unpack_pred n)
;               (PulseCore.IndirectionTheory.pack_pred n))))
;     (any_result:
;     Prims.squash (PulseCore.IndirectionTheory.compose (ff.fmap (PulseCore.IndirectionTheory.unpack_pred
;                   n))
;           (ff.fmap (PulseCore.IndirectionTheory.pack_pred n)) ==
;         ff.fmap (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.unpack_pred n)
;               (PulseCore.IndirectionTheory.pack_pred n))))
;     (b:
;     Prims.squash (PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.unpack_pred n)
;           (PulseCore.IndirectionTheory.pack_pred n) ==
;         PulseCore.IndirectionTheory.approx n)).
;     PulseCore.IndirectionTheory.compose (PulseCore.IndirectionTheory.unpack_pred n)
;       (PulseCore.IndirectionTheory.pack_pred n) ==
;     PulseCore.IndirectionTheory.approx n ==>
;     PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n h) == n /\
;     PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n h) ==
;     PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) h
; Context: While encoding a query
; While typechecking the top-level declaration ‘let unpack_pack’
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
       (HasType @x0 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a uu___140))
       (HasType @x1 (PulseCore.IndirectionTheory.functor uu___140 @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 (ApplyTT @x0 (PulseCore.IndirectionTheory.predicate uu___140 @x0 @x1))))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(65,2-66,95)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_5c58906237b76340f5e7c77f31938300 uu___140 @x0 @x1 @x2))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.IndirectionTheory.fst(65,2-66,95)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 (Tm_refine_5c58906237b76340f5e7c77f31938300 uu___140 @x0 @x1 @x2))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.IndirectionTheory.fst(65,2-66,95)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 (Tm_refine_9301da5167bad3c527b4e37e18e8208f uu___140 @x0 @x1 @x2))
                ;; def=PulseCore.IndirectionTheory.fst(22,83-22,91); use=PulseCore.IndirectionTheory.fst(66,2-66,7)
                (=
                 (PulseCore.IndirectionTheory.compose
                  (U_succ uu___140)
                  (U_succ uu___140)
                  (U_succ uu___140)
                  (PulseCore.IndirectionTheory.predicate uu___140 @x0 @x1)
                  (PulseCore.IndirectionTheory.pred_
                   uu___140
                   @x0
                   @x1
                   @x2
                   (PulseCore.IndirectionTheory.k_ uu___140 @x0 @x1))
                  (PulseCore.IndirectionTheory.predicate uu___140 @x0 @x1)
                  (ApplyTT
                   (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.unpack_pred@tok uu___140) @x0) @x1)
                   @x2)
                  (ApplyTT
                   (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.pack_pred@tok uu___140) @x0) @x1)
                   @x2))
                 (PulseCore.IndirectionTheory.approx uu___140 @x0 @x1 @x2)))
               ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.IndirectionTheory.fst(66,2-66,95)
               (and
                ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.IndirectionTheory.fst(66,2-66,95)
                (or
                 label_1
                 ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.IndirectionTheory.fst(66,2-66,95)
                 (=
                  (PulseCore.IndirectionTheory.level
                   uu___140
                   @x0
                   @x1
                   (PulseCore.IndirectionTheory.pack
                    uu___140
                    @x0
                    @x1
                    (FStar.Ghost.hide U_zero Prims.nat @x2)
                    @x3))
                  @x2))
                ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.IndirectionTheory.fst(66,2-66,95)
                (or
                 label_2
                 ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.IndirectionTheory.fst(66,2-66,95)
                 (=
                  (PulseCore.IndirectionTheory.unpack
                   uu___140
                   @x0
                   @x1
                   (PulseCore.IndirectionTheory.pack
                    uu___140
                    @x0
                    @x1
                    (FStar.Ghost.hide U_zero Prims.nat @x2)
                    @x3))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.fmap@tok uu___140) @x0) @x1)
                      (PulseCore.IndirectionTheory.predicate uu___140 @x0 @x1))
                     (PulseCore.IndirectionTheory.predicate uu___140 @x0 @x1))
                    (PulseCore.IndirectionTheory.approx uu___140 @x0 @x1 @x2))
                   @x3)))))
              :qid @query.3)))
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

; QUERY ID: (PulseCore.IndirectionTheory.unpack_pack, 1)
; STATUS: unsat
