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
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.IndirectionTheory.id (Universe Term) Term)
(declare-fun PulseCore.IndirectionTheory.id@tok (Universe) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Inv (Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Inv_@_0 (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Inv_@x (Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.None (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.None_@x (Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Pred (Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Pred_@_0 (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Pred_@x (Term) Term)
(declare-fun PulseCore.KnotInstantiation.address () Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.hogs_val_ (Term) Term)
; token
(declare-fun PulseCore.KnotInstantiation.hogs_val_@tok () Term)
(declare-fun PulseCore.KnotInstantiation.hogvs (Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_hogs_val (Term Term Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_hogvs (Term Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_hogvs@tok () Term)
(declare-fun Tm_abs_02546a65dbe76eb32e48ce8f2f760bad (Term Universe) Term)
(declare-fun Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 (Term Term) Term)
(declare-fun Tm_abs_17a671d2b8bd69015b72604bed05f37c (Term Term) Term)
(declare-fun Tm_abs_620f9150057ac57f3ccc9827cceff1bf (Term Term Term Term) Term)
(declare-fun Tm_abs_78979cd36e79961f7359eeabf6474cfa (Term Universe) Term)
(declare-fun Tm_abs_953e197924a263f228877fe052671270 (Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b (Term) Term)
; _: address -> Type
(declare-fun Tm_arrow_0901993f86a11194fb44afbdf232bc68 () Term)
; x: hogvs a -> F.restricted_t address (fun _ -> hogs_val_ b)
(declare-fun Tm_arrow_0f8558cf3dd02acaed9f8451c7070079 (Term Term) Term)
; FStar.FunctionalExtensionality.restricted_t a (fun _ -> a)
(declare-fun Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 (Universe) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: hogvs a -> Type
(declare-fun Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36 (Term) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: a -> Type
(declare-fun Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b (Term Universe) Term)
; a: address -> hogs_val_ b
(declare-fun Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e (Term) Term)
; x: a -> a
(declare-fun Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 (Term Universe) Term)
; _: x -> y
(declare-fun Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d (Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; f: (_: a -> b) -> F.restricted_t (hogvs a) (fun _ -> hogvs b)
(declare-fun Tm_arrow_f837feeed2f6db72ed7123cbda92167a () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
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
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.Inv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Inv
    (PulseCore.KnotInstantiation.Inv_@x __@x0)
    (PulseCore.KnotInstantiation.Inv_@_0 __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (= __@x0 (PulseCore.KnotInstantiation.None (PulseCore.KnotInstantiation.None_@x __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.Pred ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 121)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Pred
    (PulseCore.KnotInstantiation.Pred_@x __@x0)
    (PulseCore.KnotInstantiation.Pred_@_0 __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.map_hogvs@tok))
  :named @kick_partial_app_f1b3945903117f84bda0e7be84d3eb2c))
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
; interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(25,36-25,43); use=PulseCore.KnotInstantiation.fst(25,36-25,47)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0901993f86a11194fb44afbdf232bc68)
     (and
      ;; def=PulseCore.KnotInstantiation.fst(25,36-25,43); use=PulseCore.KnotInstantiation.fst(25,36-25,47)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_0901993f86a11194fb44afbdf232bc68))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_0901993f86a11194fb44afbdf232bc68))
; interpretation_Tm_arrow_0f8558cf3dd02acaed9f8451c7070079
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,11-28,20); use=PulseCore.KnotInstantiation.fst(28,4-28,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0f8558cf3dd02acaed9f8451c7070079 @x1 @x2))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(28,11-28,20); use=PulseCore.KnotInstantiation.fst(28,4-28,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.KnotInstantiation.hogvs @x1))
         (HasType
          (ApplyTT @x0 @x3)
          (FStar.FunctionalExtensionality.restricted_t
           U_zero
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.KnotInstantiation.address
           (Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x2))))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_0f8558cf3dd02acaed9f8451c7070079.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0f8558cf3dd02acaed9f8451c7070079 @x1 @x2)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_0f8558cf3dd02acaed9f8451c7070079))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_0f8558cf3dd02acaed9f8451c7070079))
; interpretation_Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,34-27,41); use=PulseCore.KnotInstantiation.fst(27,34-27,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36 @x1))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(27,34-27,41); use=PulseCore.KnotInstantiation.fst(27,34-27,45)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.KnotInstantiation.hogvs @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36 @x1)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36))
; interpretation_Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,39-28,46); use=PulseCore.KnotInstantiation.fst(28,32-28,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e @x1))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(28,39-28,46); use=PulseCore.KnotInstantiation.fst(28,32-28,38)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x2) (PulseCore.KnotInstantiation.hogs_val_ @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e @x1)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e))
; interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x2))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
; interpretation_Tm_arrow_f837feeed2f6db72ed7123cbda92167a
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,15-27,19); use=PulseCore.KnotInstantiation.fst(27,23-27,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_f837feeed2f6db72ed7123cbda92167a)
     (and
      ;; def=PulseCore.KnotInstantiation.fst(27,15-27,19); use=PulseCore.KnotInstantiation.fst(27,23-27,29)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x3 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (FStar.FunctionalExtensionality.restricted_t
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (PulseCore.KnotInstantiation.hogvs @x1)
           (Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_f837feeed2f6db72ed7123cbda92167a.1))
      (IsTotFun @x0)
      ;; def=PulseCore.KnotInstantiation.fst(27,15-27,19); use=PulseCore.KnotInstantiation.fst(27,23-27,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_f837feeed2f6db72ed7123cbda92167a.2))
      ;; def=PulseCore.KnotInstantiation.fst(27,15-27,19); use=PulseCore.KnotInstantiation.fst(27,23-27,29)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_f837feeed2f6db72ed7123cbda92167a.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_f837feeed2f6db72ed7123cbda92167a))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_f837feeed2f6db72ed7123cbda92167a))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_f837feeed2f6db72ed7123cbda92167a))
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
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 116 (Term_constr_id (PulseCore.KnotInstantiation.Inv @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Inv))
  :named constructor_distinct_PulseCore.KnotInstantiation.Inv))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term))
   (! (= 111 (Term_constr_id (PulseCore.KnotInstantiation.None @x0)))
    :pattern ((PulseCore.KnotInstantiation.None @x0))
    :qid constructor_distinct_PulseCore.KnotInstantiation.None))
  :named constructor_distinct_PulseCore.KnotInstantiation.None))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 121 (Term_constr_id (PulseCore.KnotInstantiation.Pred @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Pred))
  :named constructor_distinct_PulseCore.KnotInstantiation.Pred))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@x0 Term))
   (! (= 104 (Term_constr_id (PulseCore.KnotInstantiation.hogs_val_ @x0)))
    :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
    :qid constructor_distinct_PulseCore.KnotInstantiation.hogs_val_))
  :named constructor_distinct_PulseCore.KnotInstantiation.hogs_val_))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid data_elim_PulseCore.KnotInstantiation.Inv))
  :named data_elim_PulseCore.KnotInstantiation.Inv))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.None @x1)
      (PulseCore.KnotInstantiation.hogs_val_ @x2))
     (HasTypeFuel @u0 @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.None @x1)
       (PulseCore.KnotInstantiation.hogs_val_ @x2)))
    :qid data_elim_PulseCore.KnotInstantiation.None))
  :named data_elim_PulseCore.KnotInstantiation.None))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (and
      (HasTypeFuel @u0 @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid data_elim_PulseCore.KnotInstantiation.Pred))
  :named data_elim_PulseCore.KnotInstantiation.Pred))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x1))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Inv@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Inv@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.None @x1)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.None @x1)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.None@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.None@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 @x1))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Pred@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Pred@tok))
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
; Equation for PulseCore.KnotInstantiation.address
;;; Fact-ids: Name PulseCore.KnotInstantiation.address; Namespace PulseCore.KnotInstantiation
(assert
 (! (= PulseCore.KnotInstantiation.address (FStar.Ghost.erased U_zero Prims.nat))
  :named equation_PulseCore.KnotInstantiation.address))
; Equation for PulseCore.KnotInstantiation.hogvs
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(25,4-25,9); use=PulseCore.KnotInstantiation.fst(25,4-25,9)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.hogvs @x0)
     (FStar.FunctionalExtensionality.restricted_t
      U_zero
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.KnotInstantiation.address
      (Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x0)))
    :pattern ((PulseCore.KnotInstantiation.hogvs @x0))
    :qid equation_PulseCore.KnotInstantiation.hogvs))
  :named equation_PulseCore.KnotInstantiation.hogvs))
; Equation for PulseCore.KnotInstantiation.map_hogs_val
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,4-38,16); use=PulseCore.KnotInstantiation.fsti(38,4-38,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3)
     (let ((@lb4 @x3))
      (ite
       (is-PulseCore.KnotInstantiation.None @lb4)
       (PulseCore.KnotInstantiation.None @x1)
       (ite
        (is-PulseCore.KnotInstantiation.Pred @lb4)
        (PulseCore.KnotInstantiation.Pred
         @x1
         (ApplyTT @x2 (PulseCore.KnotInstantiation.Pred_@_0 @lb4)))
        (ite
         (is-PulseCore.KnotInstantiation.Inv @lb4)
         (PulseCore.KnotInstantiation.Inv
          @x1
          (ApplyTT @x2 (PulseCore.KnotInstantiation.Inv_@_0 @lb4)))
         Tm_unit)))))
    :pattern ((PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3))
    :qid equation_PulseCore.KnotInstantiation.map_hogs_val))
  :named equation_PulseCore.KnotInstantiation.map_hogs_val))
; Equation for PulseCore.KnotInstantiation.map_hogvs
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,4-27,13); use=PulseCore.KnotInstantiation.fst(27,4-27,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      (PulseCore.KnotInstantiation.hogvs @x0)
      (Tm_abs_17a671d2b8bd69015b72604bed05f37c @x0 @x1)
      (Tm_abs_953e197924a263f228877fe052671270 @x0 @x1 @x2)))
    :pattern ((PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x2))
    :qid equation_PulseCore.KnotInstantiation.map_hogvs))
  :named equation_PulseCore.KnotInstantiation.map_hogvs))
; fresh token
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (= 105 (Term_constr_id PulseCore.KnotInstantiation.hogs_val_@tok))
  :named fresh_token_PulseCore.KnotInstantiation.hogs_val_@tok))
; inversion axiom
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2))
     (or
      (and
       (is-PulseCore.KnotInstantiation.None @x1)
       (= @x2 (PulseCore.KnotInstantiation.None_@x @x1)))
      (and (is-PulseCore.KnotInstantiation.Inv @x1) (= @x2 (PulseCore.KnotInstantiation.Inv_@x @x1)))
      (and
       (is-PulseCore.KnotInstantiation.Pred @x1)
       (= @x2 (PulseCore.KnotInstantiation.Pred_@x @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (PulseCore.KnotInstantiation.hogs_val_ @x2)))
    :qid fuel_guarded_inversion_PulseCore.KnotInstantiation.hogs_val_))
  :named fuel_guarded_inversion_PulseCore.KnotInstantiation.hogs_val_))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.address; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.address (Tm_type U_zero))
  :named function_token_typing_PulseCore.KnotInstantiation.address))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,4-27,13); use=PulseCore.KnotInstantiation.fst(27,4-27,13)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.KnotInstantiation.map_hogvs@tok Tm_arrow_f837feeed2f6db72ed7123cbda92167a))
     ;; def=PulseCore.KnotInstantiation.fst(27,4-27,13); use=PulseCore.KnotInstantiation.fst(27,4-27,13)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_hogvs@tok @x1) @x2) @x3)
        (PulseCore.KnotInstantiation.map_hogvs @x1 @x2 @x3))
       :pattern ((PulseCore.KnotInstantiation.map_hogvs @x1 @x2 @x3))
       :qid function_token_typing_PulseCore.KnotInstantiation.map_hogvs.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.map_hogvs@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.map_hogvs))
  :named function_token_typing_PulseCore.KnotInstantiation.map_hogvs))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; interpretation_Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fst(27,42-27,45)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x1 @x2) @x0)
     (PulseCore.KnotInstantiation.hogvs @x2))
    :pattern ((ApplyTT (Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5))
  :named interpretation_Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5))
; interpretation_Tm_abs_17a671d2b8bd69015b72604bed05f37c
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(117,56-117,72); use=PulseCore.KnotInstantiation.fst(28,32-28,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_17a671d2b8bd69015b72604bed05f37c @x1 @x2) @x0)
     (FStar.FunctionalExtensionality.restricted_t
      U_zero
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.KnotInstantiation.address
      (Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x2)))
    :pattern ((ApplyTT (Tm_abs_17a671d2b8bd69015b72604bed05f37c @x1 @x2) @x0))
    :qid interpretation_Tm_abs_17a671d2b8bd69015b72604bed05f37c))
  :named interpretation_Tm_abs_17a671d2b8bd69015b72604bed05f37c))
; interpretation_Tm_abs_620f9150057ac57f3ccc9827cceff1bf
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,56-28,76); use=PulseCore.KnotInstantiation.fst(28,56-28,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_620f9150057ac57f3ccc9827cceff1bf @x1 @x2 @x3 @x4) @x0)
     (PulseCore.KnotInstantiation.map_hogs_val @x2 @x1 @x3 (ApplyTT @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_620f9150057ac57f3ccc9827cceff1bf @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_620f9150057ac57f3ccc9827cceff1bf))
  :named interpretation_Tm_abs_620f9150057ac57f3ccc9827cceff1bf))
; interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(21,15-21,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u2) @x0) @x1)
    :pattern ((ApplyTT (Tm_abs_78979cd36e79961f7359eeabf6474cfa @x1 @u2) @x0))
    :qid interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
  :named interpretation_Tm_abs_78979cd36e79961f7359eeabf6474cfa))
; interpretation_Tm_abs_953e197924a263f228877fe052671270
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,30-28,76); use=PulseCore.KnotInstantiation.fst(28,30-28,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_953e197924a263f228877fe052671270 @x1 @x2 @x3) @x0)
     (FStar.FunctionalExtensionality.on_domain
      U_zero
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      PulseCore.KnotInstantiation.address
      (Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x2)
      (Tm_abs_620f9150057ac57f3ccc9827cceff1bf @x2 @x1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_953e197924a263f228877fe052671270 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_953e197924a263f228877fe052671270))
  :named interpretation_Tm_abs_953e197924a263f228877fe052671270))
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
; interpretation_Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fst(25,44-25,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x1) @x0)
     (PulseCore.KnotInstantiation.hogs_val_ @x1))
    :pattern ((ApplyTT (Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x1) @x0))
    :qid interpretation_Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b))
  :named interpretation_Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b))
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (and
   (IsTotFun PulseCore.KnotInstantiation.hogs_val_@tok)
   ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType
       (PulseCore.KnotInstantiation.hogs_val_ @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
     :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
     :qid kinding_PulseCore.KnotInstantiation.hogs_val_@tok)))
  :named kinding_PulseCore.KnotInstantiation.hogs_val_@tok))
; kinding_Tm_arrow_0901993f86a11194fb44afbdf232bc68
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_0901993f86a11194fb44afbdf232bc68
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_0901993f86a11194fb44afbdf232bc68))
; kinding_Tm_arrow_0f8558cf3dd02acaed9f8451c7070079
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,11-28,20); use=PulseCore.KnotInstantiation.fst(28,4-28,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_0f8558cf3dd02acaed9f8451c7070079 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_0f8558cf3dd02acaed9f8451c7070079 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_0f8558cf3dd02acaed9f8451c7070079))
  :named kinding_Tm_arrow_0f8558cf3dd02acaed9f8451c7070079))
; kinding_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,37-111,72); use=PulseCore.IndirectionTheory.fsti(21,8-21,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6))
  :named kinding_Tm_arrow_3a7f35f6b69b2561a1824e9fe06897d6))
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
; kinding_Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,34-27,41); use=PulseCore.KnotInstantiation.fst(27,34-27,45)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36))
  :named kinding_Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36))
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
; kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,13-21,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1)))
    :pattern ((HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
; kinding_Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,39-28,46); use=PulseCore.KnotInstantiation.fst(28,32-28,38)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e))
  :named kinding_Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e))
; kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49
;;; Fact-ids: Name PulseCore.IndirectionTheory.id; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(21,8-21,9); use=PulseCore.IndirectionTheory.fsti(21,31-21,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_de29e1a1f840d6fc72ce528949d57a49 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
  :named kinding_Tm_arrow_de29e1a1f840d6fc72ce528949d57a49))
; kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,18-38,22); use=PulseCore.KnotInstantiation.fsti(38,27-38,31)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
  :named kinding_Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_f837feeed2f6db72ed7123cbda92167a
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_f837feeed2f6db72ed7123cbda92167a
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_f837feeed2f6db72ed7123cbda92167a))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_Less_Bar_Greater; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
  :named non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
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
;;; Fact-ids: Name FStar.Tactics.MApply.termable; Namespace FStar.Tactics.MApply; Name FStar.Tactics.MApply.Mktermable; Namespace FStar.Tactics.MApply
(assert
 (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
  :named non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.discard; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
  :named non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Inv_@_0 (PulseCore.KnotInstantiation.Inv @x0 @x1)) @x1)
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Inv_@_0))
  :named projection_inverse_PulseCore.KnotInstantiation.Inv_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Inv_@x (PulseCore.KnotInstantiation.Inv @x0 @x1)) @x0)
    :pattern ((PulseCore.KnotInstantiation.Inv @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Inv_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.Inv_@x))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(27,4-27,8); use=PulseCore.KnotInstantiation.fsti(27,4-27,8)
  (forall ((@x0 Term))
   (! (= (PulseCore.KnotInstantiation.None_@x (PulseCore.KnotInstantiation.None @x0)) @x0)
    :pattern ((PulseCore.KnotInstantiation.None @x0))
    :qid projection_inverse_PulseCore.KnotInstantiation.None_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.None_@x))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Pred_@_0 (PulseCore.KnotInstantiation.Pred @x0 @x1)) @x1)
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Pred_@_0))
  :named projection_inverse_PulseCore.KnotInstantiation.Pred_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.Pred_@x (PulseCore.KnotInstantiation.Pred @x0 @x1)) @x0)
    :pattern ((PulseCore.KnotInstantiation.Pred @x0 @x1))
    :qid projection_inverse_PulseCore.KnotInstantiation.Pred_@x))
  :named projection_inverse_PulseCore.KnotInstantiation.Pred_@x))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(28,4-28,7); use=PulseCore.KnotInstantiation.fsti(28,4-28,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Inv @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x2
       (PulseCore.KnotInstantiation.Inv @x1 @x2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Inv @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Inv))
  :named subterm_ordering_PulseCore.KnotInstantiation.Inv))
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(29,4-29,8); use=PulseCore.KnotInstantiation.fsti(29,4-29,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Pred @x1 @x2)
      (PulseCore.KnotInstantiation.hogs_val_ @x3))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x2
       (PulseCore.KnotInstantiation.Pred @x1 @x2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Pred @x1 @x2)
       (PulseCore.KnotInstantiation.hogs_val_ @x3)))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Pred))
  :named subterm_ordering_PulseCore.KnotInstantiation.Pred))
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
; name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.None; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Inv; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(26,10-26,19); use=PulseCore.KnotInstantiation.fsti(26,10-26,19)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.hogs_val_@tok @x0)
     (PulseCore.KnotInstantiation.hogs_val_ @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.hogs_val_@tok @x0))
    :pattern ((PulseCore.KnotInstantiation.hogs_val_ @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.hogs_val_@tok))
  :named token_correspondence_PulseCore.KnotInstantiation.hogs_val_@tok))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,4-27,13); use=PulseCore.KnotInstantiation.fst(27,4-27,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_hogvs@tok @x0) @x1) @x2)
     (PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_hogvs@tok @x0) @x1) @x2))
    :qid token_correspondence_PulseCore.KnotInstantiation.map_hogvs))
  :named token_correspondence_PulseCore.KnotInstantiation.map_hogvs))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.address; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.address (Tm_type U_zero))
  :named typing_PulseCore.KnotInstantiation.address))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(25,4-25,9); use=PulseCore.KnotInstantiation.fst(25,4-25,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
     (HasType
      (PulseCore.KnotInstantiation.hogvs @x0)
      (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern ((PulseCore.KnotInstantiation.hogvs @x0))
    :qid typing_PulseCore.KnotInstantiation.hogvs))
  :named typing_PulseCore.KnotInstantiation.hogvs))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(38,4-38,16); use=PulseCore.KnotInstantiation.fsti(38,4-38,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x2 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1))
      (HasType @x3 (PulseCore.KnotInstantiation.hogs_val_ @x0)))
     (HasType
      (PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3)
      (PulseCore.KnotInstantiation.hogs_val_ @x1)))
    :pattern ((PulseCore.KnotInstantiation.map_hogs_val @x0 @x1 @x2 @x3))
    :qid typing_PulseCore.KnotInstantiation.map_hogs_val))
  :named typing_PulseCore.KnotInstantiation.map_hogs_val))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,4-27,13); use=PulseCore.KnotInstantiation.fst(27,4-27,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x2 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)))
     (HasType
      (PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x2)
      (FStar.FunctionalExtensionality.restricted_t
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (PulseCore.KnotInstantiation.hogvs @x0)
       (Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x0 @x1))))
    :pattern ((PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x2))
    :qid typing_PulseCore.KnotInstantiation.map_hogvs))
  :named typing_PulseCore.KnotInstantiation.map_hogvs))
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
; typing_Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fst(27,42-27,45)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x0 @x1)
     (Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36 @x0))
    :pattern ((Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x0 @x1))
    :qid typing_Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5))
  :named typing_Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5))
; typing_Tm_abs_17a671d2b8bd69015b72604bed05f37c
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(117,56-117,72); use=PulseCore.KnotInstantiation.fst(28,32-28,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_17a671d2b8bd69015b72604bed05f37c @x0 @x1)
     (Tm_arrow_52754f23e9f4bbdf1e5cbdcb15824c36 @x0))
    :pattern ((Tm_abs_17a671d2b8bd69015b72604bed05f37c @x0 @x1))
    :qid typing_Tm_abs_17a671d2b8bd69015b72604bed05f37c))
  :named typing_Tm_abs_17a671d2b8bd69015b72604bed05f37c))
; typing_Tm_abs_620f9150057ac57f3ccc9827cceff1bf
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,56-28,76); use=PulseCore.KnotInstantiation.fst(28,56-28,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_620f9150057ac57f3ccc9827cceff1bf @x0 @x1 @x2 @x3)
     (Tm_arrow_7ba64ea062526cf0e54ee9e1d7940f9e @x0))
    :pattern ((Tm_abs_620f9150057ac57f3ccc9827cceff1bf @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_620f9150057ac57f3ccc9827cceff1bf))
  :named typing_Tm_abs_620f9150057ac57f3ccc9827cceff1bf))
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
; typing_Tm_abs_953e197924a263f228877fe052671270
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(28,30-28,76); use=PulseCore.KnotInstantiation.fst(28,30-28,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_953e197924a263f228877fe052671270 @x0 @x1 @x2)
     (Tm_arrow_0f8558cf3dd02acaed9f8451c7070079 @x0 @x1))
    :pattern ((Tm_abs_953e197924a263f228877fe052671270 @x0 @x1 @x2))
    :qid typing_Tm_abs_953e197924a263f228877fe052671270))
  :named typing_Tm_abs_953e197924a263f228877fe052671270))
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
; typing_Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogvs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fst(25,44-25,47)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x0)
     Tm_arrow_0901993f86a11194fb44afbdf232bc68)
    :pattern ((Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b @x0))
    :qid typing_Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b))
  :named typing_Tm_abs_f25ace6bd8af12ca4b9800fcdfa3968b))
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
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.id @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.id@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
    :qid @kick_partial_app_9c48e5810f4ce2ad0b927d05f3de16a2))
  :named @kick_partial_app_9c48e5810f4ce2ad0b927d05f3de16a2))
; Encoding query formula : forall (a: Type) (x: PulseCore.KnotInstantiation.hogvs a).
;   (* - Could not prove post-condition *)
;   forall (x: PulseCore.KnotInstantiation.hogvs a).
;     (* - Could not prove post-condition *)
;     forall (_: PulseCore.KnotInstantiation.address).
;       (* - Could not prove post-condition *)
;       PulseCore.KnotInstantiation.map_hogvs PulseCore.IndirectionTheory.id x _ ==
;       PulseCore.IndirectionTheory.id x _
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_hogvs_id’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x1 (PulseCore.KnotInstantiation.hogvs @x0)))
      ;; def=PulseCore.KnotInstantiation.fst(41,2-42,50); use=PulseCore.KnotInstantiation.fst(41,2-42,50)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.KnotInstantiation.hogvs @x0))
         ;; def=PulseCore.KnotInstantiation.fst(42,4-42,50); use=PulseCore.KnotInstantiation.fst(42,4-42,50)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 PulseCore.KnotInstantiation.address)
            ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(42,48-42,50)
            (or
             label_1
             ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(42,48-42,50)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_hogvs@tok @x0) @x0)
                 (PulseCore.IndirectionTheory.id (U_succ (U_succ (U_succ (U_succ U_zero)))) @x0))
                @x2)
               @x3)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (PulseCore.IndirectionTheory.id@tok (U_succ (U_succ (U_succ (U_succ U_zero)))))
                 (PulseCore.KnotInstantiation.hogvs @x0))
                @x2)
               @x3))))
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

; QUERY ID: (PulseCore.KnotInstantiation.map_hogvs_id, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 PulseCore.IndirectionTheory.compose
 (Universe Universe Universe Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_5a3faa86d9217d131d7445e3120e3d25 (Term Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b (Term Universe Universe Term) Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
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
; interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b
;;; Fact-ids: Name FStar.FunctionalExtensionality.op_Hat_Subtraction_Greater; Namespace FStar.FunctionalExtensionality
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=FStar.FunctionalExtensionality.fsti(111,70-111,71)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0) @x4)
    :pattern ((ApplyTT (Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b @x1 @u2 @u3 @x4) @x0))
    :qid interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
  :named interpretation_Tm_abs_c7742d0fbb87f5c9ac7ab82c7907380b))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






(declare-fun Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
      (= (ApplyTT @x2 @x3) (ApplyTT @x4 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; haseq for Tm_refine_93485bae8aa169fc1f8442e19db0b2a4
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2))))
    :qid haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; x: hogvs a -> squash (b x == b x)
(declare-fun Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba (Term Term Term) Term)
; kinding_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,34-27,41); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba))
  :named kinding_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,34-27,41); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba @x2 @x3 @x4)))
    :qid PulseCore.KnotInstantiation_pre_typing_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba))
  :named PulseCore.KnotInstantiation_pre_typing_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba))
; interpretation_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(27,34-27,41); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba @x1 @x2 @x3))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(27,34-27,41); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.KnotInstantiation.hogvs @x1))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x4 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba @x1 @x2 @x3)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba))
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (b2c: (_: b -> c)) (a2b: (_: a -> b)).
;   (* - Could not prove post-condition *)
;   forall (b:
;     FStar.FunctionalExtensionality.restricted_t (PulseCore.KnotInstantiation.hogvs a)
;       (fun _ -> PulseCore.KnotInstantiation.hogvs c)).
;     PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_hogvs b2c)
;       (PulseCore.KnotInstantiation.map_hogvs a2b) ==
;     b ==>
;     (forall (b:
;         FStar.FunctionalExtensionality.restricted_t (PulseCore.KnotInstantiation.hogvs a)
;           (fun _ -> PulseCore.KnotInstantiation.hogvs c)).
;         PulseCore.KnotInstantiation.map_hogvs (PulseCore.IndirectionTheory.compose b2c a2b) == b ==>
;         (forall (x: PulseCore.KnotInstantiation.hogvs a).
;             (* - Could not prove post-condition *)
;             forall (_: PulseCore.KnotInstantiation.address).
;               (* - Could not prove post-condition *) b x _ == b x _) /\
;         (forall (any_result: (x: PulseCore.KnotInstantiation.hogvs a -> Prims.squash (b x == b x)))
;             (any_result: Prims.squash (b == b)).
;             b == b ==>
;             PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_hogvs b2c)
;               (PulseCore.KnotInstantiation.map_hogvs a2b) ==
;             PulseCore.KnotInstantiation.map_hogvs (PulseCore.IndirectionTheory.compose b2c a2b)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_hogvs_comp’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x3 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
       (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType
           @x5
           (FStar.FunctionalExtensionality.restricted_t
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (PulseCore.KnotInstantiation.hogvs @x0)
            (Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x0 @x2)))
          ;; def=PulseCore.KnotInstantiation.fst(47,6-47,51); use=PulseCore.KnotInstantiation.fst(47,6-47,51)
          (=
           (PulseCore.IndirectionTheory.compose
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (PulseCore.KnotInstantiation.hogvs @x0)
            (PulseCore.KnotInstantiation.hogvs @x1)
            (PulseCore.KnotInstantiation.hogvs @x2)
            (PulseCore.KnotInstantiation.map_hogvs @x1 @x2 @x3)
            (PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x4))
           @x5))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (FStar.FunctionalExtensionality.restricted_t
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (PulseCore.KnotInstantiation.hogvs @x0)
               (Tm_abs_0ab3d45aaee3ec06134d0311afbb74c5 @x0 @x2)))
             ;; def=PulseCore.KnotInstantiation.fst(48,6-48,39); use=PulseCore.KnotInstantiation.fst(48,6-48,39)
             (=
              (PulseCore.KnotInstantiation.map_hogvs
               @x0
               @x2
               (PulseCore.IndirectionTheory.compose
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                @x0
                @x1
                @x2
                @x3
                @x4))
              @x6))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
            (and
             ;; def=PulseCore.KnotInstantiation.fst(47,1-49,58); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (PulseCore.KnotInstantiation.hogvs @x0))
                ;; def=PulseCore.KnotInstantiation.fst(49,25-49,58); use=PulseCore.KnotInstantiation.fst(49,25-49,58)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 PulseCore.KnotInstantiation.address)
                   ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(49,56-49,58)
                   (or
                    label_1
                    ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(49,56-49,58)
                    (= (ApplyTT (ApplyTT @x5 @x7) @x8) (ApplyTT (ApplyTT @x6 @x7) @x8))))
                  :qid @query.4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (Tm_arrow_ef13be985b75cdcad853e18cb5d4f3ba @x0 @x5 @x6))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(47,1-49,58)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x6))
                    ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(49,2-49,7)
                    (= @x5 @x6))
                   ;; def=PulseCore.KnotInstantiation.fst(45,10-46,40); use=PulseCore.KnotInstantiation.fst(49,2-49,58)
                   (or
                    label_2
                    ;; def=PulseCore.KnotInstantiation.fst(45,10-46,40); use=PulseCore.KnotInstantiation.fst(49,2-49,58)
                    (=
                     (PulseCore.IndirectionTheory.compose
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (PulseCore.KnotInstantiation.hogvs @x0)
                      (PulseCore.KnotInstantiation.hogvs @x1)
                      (PulseCore.KnotInstantiation.hogvs @x2)
                      (PulseCore.KnotInstantiation.map_hogvs @x1 @x2 @x3)
                      (PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x4))
                     (PulseCore.KnotInstantiation.map_hogvs
                      @x0
                      @x2
                      (PulseCore.IndirectionTheory.compose
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x0
                       @x1
                       @x2
                       @x3
                       @x4)))))
                  :qid @query.6)))
               :qid @query.5))))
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

; QUERY ID: (PulseCore.KnotInstantiation.map_hogvs_comp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun PulseCore.BaseHeapSig.mem (Universe) Term)
(declare-fun PulseCore.Heap2.heap (Universe) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Mkpremem_ (Term Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem__@current_loc (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem__@hogs (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem__@saved_credits (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem__@timeless_heap (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem__@x (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc (Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs (Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits (Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap (Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_premem (Term Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_premem@tok () Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.premem_ (Term) Term)
; token
(declare-fun PulseCore.KnotInstantiation.premem_@tok () Term)
(declare-fun PulseCore.MemoryAlt.mem (Universe) Term)
(declare-fun Tm_abs_383280d54d30f5ced80d26f55bbe449f (Term Term) Term)
(declare-fun Tm_abs_b83a01d9226edc174b26343456c0e93b (Term Term Term) Term)
; m: premem_ a -> premem_ b
(declare-fun Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7 (Term Term) Term)
; _: premem_ a -> Type
(declare-fun Tm_arrow_548dee919eeda916a10d46a6be493b9f (Term) Term)
; f: (_: a -> b) -> F.restricted_t (premem_ a) (fun _ -> premem_ b)
(declare-fun Tm_arrow_612ce89e5474bfd4d35766d9822f2327 () Term)
(declare-fun Tm_refine_ccd671017f62b43d484fe9e6f26824da (Term) Term)
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.Mkpremem_ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 228)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Mkpremem_
    (PulseCore.KnotInstantiation.Mkpremem__@x __@x0)
    (PulseCore.KnotInstantiation.Mkpremem__@hogs __@x0)
    (PulseCore.KnotInstantiation.Mkpremem__@saved_credits __@x0)
    (PulseCore.KnotInstantiation.Mkpremem__@current_loc __@x0)
    (PulseCore.KnotInstantiation.Mkpremem__@timeless_heap __@x0)))))
; interpretation_Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(38,11-38,22); use=PulseCore.KnotInstantiation.fst(38,4-38,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7 @x1 @x2))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(38,11-38,22); use=PulseCore.KnotInstantiation.fst(38,4-38,10)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.KnotInstantiation.premem_ @x1))
         (HasType (ApplyTT @x0 @x3) (PulseCore.KnotInstantiation.premem_ @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7 @x1 @x2)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7))
; interpretation_Tm_arrow_548dee919eeda916a10d46a6be493b9f
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,34-37,43); use=PulseCore.KnotInstantiation.fst(37,34-37,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_548dee919eeda916a10d46a6be493b9f @x1))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(37,34-37,43); use=PulseCore.KnotInstantiation.fst(37,34-37,47)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.KnotInstantiation.premem_ @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_548dee919eeda916a10d46a6be493b9f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_548dee919eeda916a10d46a6be493b9f @x1)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_548dee919eeda916a10d46a6be493b9f))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_548dee919eeda916a10d46a6be493b9f))
; interpretation_Tm_arrow_612ce89e5474bfd4d35766d9822f2327
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,16-37,20); use=PulseCore.KnotInstantiation.fst(37,25-37,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_612ce89e5474bfd4d35766d9822f2327)
     (and
      ;; def=PulseCore.KnotInstantiation.fst(37,16-37,20); use=PulseCore.KnotInstantiation.fst(37,25-37,29)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x3 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (FStar.FunctionalExtensionality.restricted_t
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (PulseCore.KnotInstantiation.premem_ @x1)
           (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x1 @x2))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_612ce89e5474bfd4d35766d9822f2327.1))
      (IsTotFun @x0)
      ;; def=PulseCore.KnotInstantiation.fst(37,16-37,20); use=PulseCore.KnotInstantiation.fst(37,25-37,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_612ce89e5474bfd4d35766d9822f2327.2))
      ;; def=PulseCore.KnotInstantiation.fst(37,16-37,20); use=PulseCore.KnotInstantiation.fst(37,25-37,29)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_612ce89e5474bfd4d35766d9822f2327.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_612ce89e5474bfd4d35766d9822f2327))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_612ce89e5474bfd4d35766d9822f2327))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_612ce89e5474bfd4d35766d9822f2327))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 228 (Term_constr_id (PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Mkpremem_))
  :named constructor_distinct_PulseCore.KnotInstantiation.Mkpremem_))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term))
   (! (= 221 (Term_constr_id (PulseCore.KnotInstantiation.premem_ @x0)))
    :pattern ((PulseCore.KnotInstantiation.premem_ @x0))
    :qid constructor_distinct_PulseCore.KnotInstantiation.premem_))
  :named constructor_distinct_PulseCore.KnotInstantiation.premem_))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)
      (PulseCore.KnotInstantiation.premem_ @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 (PulseCore.KnotInstantiation.hogvs @x6))
      (HasTypeFuel @u0 @x3 (FStar.Ghost.erased U_zero Prims.nat))
      (HasTypeFuel @u0 @x4 Pulse.Lib.Loc.loc_id)
      (HasTypeFuel @u0 @x5 (PulseCore.MemoryAlt.mem U_zero))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)
       (PulseCore.KnotInstantiation.premem_ @x6)))
    :qid data_elim_PulseCore.KnotInstantiation.Mkpremem_))
  :named data_elim_PulseCore.KnotInstantiation.Mkpremem_))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasTypeFuel @u0 @x2 (PulseCore.KnotInstantiation.hogvs @x1))
      (HasTypeFuel @u0 @x3 (FStar.Ghost.erased U_zero Prims.nat))
      (HasTypeFuel @u0 @x4 Pulse.Lib.Loc.loc_id)
      (HasTypeFuel @u0 @x5 (PulseCore.MemoryAlt.mem U_zero)))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)
      (PulseCore.KnotInstantiation.premem_ @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)
       (PulseCore.KnotInstantiation.premem_ @x1)))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Mkpremem_@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Mkpremem_@tok))
; Equation for PulseCore.BaseHeapSig.mem
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (= (PulseCore.BaseHeapSig.mem @u0) (PulseCore.Heap2.heap @u0))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid equation_PulseCore.BaseHeapSig.mem))
  :named equation_PulseCore.BaseHeapSig.mem))
; Equation for PulseCore.KnotInstantiation.map_premem
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,4-37,14); use=PulseCore.KnotInstantiation.fst(37,4-37,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.KnotInstantiation.map_premem @x0 @x1 @x2)
     (FStar.FunctionalExtensionality.on_domain
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      (U_succ (U_succ (U_succ (U_succ U_zero))))
      (PulseCore.KnotInstantiation.premem_ @x0)
      (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x0 @x1)
      (Tm_abs_b83a01d9226edc174b26343456c0e93b @x0 @x1 @x2)))
    :pattern ((PulseCore.KnotInstantiation.map_premem @x0 @x1 @x2))
    :qid equation_PulseCore.KnotInstantiation.map_premem))
  :named equation_PulseCore.KnotInstantiation.map_premem))
; Equation for PulseCore.MemoryAlt.mem
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (= (PulseCore.MemoryAlt.mem @u0) (PulseCore.BaseHeapSig.mem (U_succ (U_succ (U_succ @u0)))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid equation_PulseCore.MemoryAlt.mem))
  :named equation_PulseCore.MemoryAlt.mem))
; fresh token
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! (= 222 (Term_constr_id PulseCore.KnotInstantiation.premem_@tok))
  :named fresh_token_PulseCore.KnotInstantiation.premem_@tok))
; inversion axiom
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (PulseCore.KnotInstantiation.premem_ @x2))
     (and
      (is-PulseCore.KnotInstantiation.Mkpremem_ @x1)
      (= @x2 (PulseCore.KnotInstantiation.Mkpremem__@x @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (PulseCore.KnotInstantiation.premem_ @x2)))
    :qid fuel_guarded_inversion_PulseCore.KnotInstantiation.premem_))
  :named fuel_guarded_inversion_PulseCore.KnotInstantiation.premem_))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid function_token_typing_PulseCore.BaseHeapSig.mem))
  :named function_token_typing_PulseCore.BaseHeapSig.mem))
; function token typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid function_token_typing_PulseCore.Heap2.heap))
  :named function_token_typing_PulseCore.Heap2.heap))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,4-37,14); use=PulseCore.KnotInstantiation.fst(37,4-37,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.KnotInstantiation.map_premem@tok Tm_arrow_612ce89e5474bfd4d35766d9822f2327))
     ;; def=PulseCore.KnotInstantiation.fst(37,4-37,14); use=PulseCore.KnotInstantiation.fst(37,4-37,14)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem@tok @x1) @x2) @x3)
        (PulseCore.KnotInstantiation.map_premem @x1 @x2 @x3))
       :pattern ((PulseCore.KnotInstantiation.map_premem @x1 @x2 @x3))
       :qid function_token_typing_PulseCore.KnotInstantiation.map_premem.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.map_premem@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.map_premem))
  :named function_token_typing_PulseCore.KnotInstantiation.map_premem))
; function token typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid function_token_typing_PulseCore.MemoryAlt.mem))
  :named function_token_typing_PulseCore.MemoryAlt.mem))
; haseq for Tm_refine_ccd671017f62b43d484fe9e6f26824da
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(40,47-40,83); use=PulseCore.KnotInstantiation.fst(40,47-40,83)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ccd671017f62b43d484fe9e6f26824da @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ccd671017f62b43d484fe9e6f26824da @x0))))
    :qid haseqTm_refine_ccd671017f62b43d484fe9e6f26824da))
  :named haseqTm_refine_ccd671017f62b43d484fe9e6f26824da))
; interpretation_Tm_abs_383280d54d30f5ced80d26f55bbe449f
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fst(37,44-37,47)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x1 @x2) @x0)
     (PulseCore.KnotInstantiation.premem_ @x2))
    :pattern ((ApplyTT (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_383280d54d30f5ced80d26f55bbe449f))
  :named interpretation_Tm_abs_383280d54d30f5ced80d26f55bbe449f))
; interpretation_Tm_abs_b83a01d9226edc174b26343456c0e93b
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(38,34-38,66); use=PulseCore.KnotInstantiation.fst(38,34-38,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_b83a01d9226edc174b26343456c0e93b @x1 @x2 @x3) @x0)
     (PulseCore.KnotInstantiation.Mkpremem_
      @x2
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_hogvs@tok @x1) @x2) @x3)
       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x1 @x0))
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits @x1 @x0)
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc @x1 @x0)
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap @x1 @x0)))
    :pattern ((ApplyTT (Tm_abs_b83a01d9226edc174b26343456c0e93b @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_b83a01d9226edc174b26343456c0e93b))
  :named interpretation_Tm_abs_b83a01d9226edc174b26343456c0e93b))
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! (and
   (IsTotFun PulseCore.KnotInstantiation.premem_@tok)
   ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType
       (PulseCore.KnotInstantiation.premem_ @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
     :pattern ((PulseCore.KnotInstantiation.premem_ @x0))
     :qid kinding_PulseCore.KnotInstantiation.premem_@tok)))
  :named kinding_PulseCore.KnotInstantiation.premem_@tok))
; kinding_Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(38,11-38,22); use=PulseCore.KnotInstantiation.fst(38,4-38,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7))
  :named kinding_Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7))
; kinding_Tm_arrow_548dee919eeda916a10d46a6be493b9f
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,34-37,43); use=PulseCore.KnotInstantiation.fst(37,34-37,47)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_arrow_548dee919eeda916a10d46a6be493b9f @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :pattern
     ((HasType
       (Tm_arrow_548dee919eeda916a10d46a6be493b9f @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero))))))))
    :qid kinding_Tm_arrow_548dee919eeda916a10d46a6be493b9f))
  :named kinding_Tm_arrow_548dee919eeda916a10d46a6be493b9f))
; kinding_Tm_arrow_612ce89e5474bfd4d35766d9822f2327
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_612ce89e5474bfd4d35766d9822f2327
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_612ce89e5474bfd4d35766d9822f2327))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(33,2-33,13); use=PulseCore.KnotInstantiation.fst(33,2-33,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc @x0 @x1)
     (PulseCore.KnotInstantiation.Mkpremem__@current_loc @x1))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc @x0 @x1))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem__@current_loc))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem__@current_loc))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(31,2-31,6); use=PulseCore.KnotInstantiation.fst(31,2-31,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x0 @x1)
     (PulseCore.KnotInstantiation.Mkpremem__@hogs @x1))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x0 @x1))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem__@hogs))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem__@hogs))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(32,2-32,15); use=PulseCore.KnotInstantiation.fst(32,2-32,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits @x0 @x1)
     (PulseCore.KnotInstantiation.Mkpremem__@saved_credits @x1))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits @x0 @x1))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem__@saved_credits))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem__@saved_credits))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(34,2-34,15); use=PulseCore.KnotInstantiation.fst(34,2-34,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap @x0 @x1)
     (PulseCore.KnotInstantiation.Mkpremem__@timeless_heap @x1))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap @x0 @x1))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem__@timeless_heap))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem__@timeless_heap))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem__@current_loc
      (PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@current_loc))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@current_loc))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem__@hogs
      (PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@hogs))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@hogs))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem__@saved_credits
      (PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@saved_credits))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@saved_credits))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem__@timeless_heap
      (PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@timeless_heap))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@timeless_heap))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem__@x
      (PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem_ @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@x))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem__@x))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(40,47-40,83); use=PulseCore.KnotInstantiation.fst(40,47-40,83)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ccd671017f62b43d484fe9e6f26824da @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fst(40,47-40,83); use=PulseCore.KnotInstantiation.fst(40,47-40,83)
      (=
       (PulseCore.KnotInstantiation.map_hogvs
        @x2
        @x2
        (PulseCore.IndirectionTheory.id (U_succ (U_succ (U_succ (U_succ U_zero)))) @x2))
       (PulseCore.IndirectionTheory.id
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (PulseCore.KnotInstantiation.hogvs @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ccd671017f62b43d484fe9e6f26824da @x2)))
    :qid refinement_interpretation_Tm_refine_ccd671017f62b43d484fe9e6f26824da))
  :named refinement_interpretation_Tm_refine_ccd671017f62b43d484fe9e6f26824da))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(40,47-40,83); use=PulseCore.KnotInstantiation.fst(40,47-40,83)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ccd671017f62b43d484fe9e6f26824da @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ccd671017f62b43d484fe9e6f26824da @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ccd671017f62b43d484fe9e6f26824da))
  :named refinement_kinding_Tm_refine_ccd671017f62b43d484fe9e6f26824da))
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)
      (PulseCore.KnotInstantiation.premem_ @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Mkpremem_ @x1 @x2 @x3 @x4 @x5)
       (PulseCore.KnotInstantiation.premem_ @x6)))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Mkpremem_))
  :named subterm_ordering_PulseCore.KnotInstantiation.Mkpremem_))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,4-37,14); use=PulseCore.KnotInstantiation.fst(37,4-37,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem@tok @x0) @x1) @x2)
     (PulseCore.KnotInstantiation.map_premem @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem@tok @x0) @x1) @x2))
    :qid token_correspondence_PulseCore.KnotInstantiation.map_premem))
  :named token_correspondence_PulseCore.KnotInstantiation.map_premem))
; name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-30,17); use=PulseCore.KnotInstantiation.fst(30,10-30,17)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.premem_@tok @x0)
     (PulseCore.KnotInstantiation.premem_ @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.premem_@tok @x0))
    :pattern ((PulseCore.KnotInstantiation.premem_ @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.premem_@tok))
  :named token_correspondence_PulseCore.KnotInstantiation.premem_@tok))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name PulseCore.BaseHeapSig.mem; Namespace PulseCore.BaseHeapSig
(assert
 (! ;; def=PulseCore.BaseHeapSig.fsti(9,5-9,8); use=PulseCore.BaseHeapSig.fsti(9,5-9,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.BaseHeapSig.mem @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.BaseHeapSig.mem @u0))
    :qid typing_PulseCore.BaseHeapSig.mem))
  :named typing_PulseCore.BaseHeapSig.mem))
; free var typing
;;; Fact-ids: Name PulseCore.Heap2.heap; Namespace PulseCore.Heap2
(assert
 (! ;; def=PulseCore.Heap2.fsti(42,4-42,8); use=PulseCore.Heap2.fsti(42,4-42,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Heap2.heap @u0) (Tm_type (U_succ @u0)))
    :pattern ((PulseCore.Heap2.heap @u0))
    :qid typing_PulseCore.Heap2.heap))
  :named typing_PulseCore.Heap2.heap))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(33,2-33,13); use=PulseCore.KnotInstantiation.fst(33,2-33,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.premem_ @x0)))
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc @x0 @x1)
      Pulse.Lib.Loc.loc_id))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(31,2-31,6); use=PulseCore.KnotInstantiation.fst(31,2-31,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.premem_ @x0)))
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x0 @x1)
      (PulseCore.KnotInstantiation.hogvs @x0)))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(32,2-32,15); use=PulseCore.KnotInstantiation.fst(32,2-32,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.premem_ @x0)))
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits @x0 @x1)
      (FStar.Ghost.erased U_zero Prims.nat)))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(34,2-34,15); use=PulseCore.KnotInstantiation.fst(34,2-34,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.premem_ @x0)))
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap @x0 @x1)
      (PulseCore.MemoryAlt.mem U_zero)))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,4-37,14); use=PulseCore.KnotInstantiation.fst(37,4-37,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x2 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)))
     (HasType
      (PulseCore.KnotInstantiation.map_premem @x0 @x1 @x2)
      (FStar.FunctionalExtensionality.restricted_t
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (PulseCore.KnotInstantiation.premem_ @x0)
       (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x0 @x1))))
    :pattern ((PulseCore.KnotInstantiation.map_premem @x0 @x1 @x2))
    :qid typing_PulseCore.KnotInstantiation.map_premem))
  :named typing_PulseCore.KnotInstantiation.map_premem))
; free var typing
;;; Fact-ids: Name PulseCore.MemoryAlt.mem; Namespace PulseCore.MemoryAlt
(assert
 (! ;; def=PulseCore.MemoryAlt.fsti(26,4-26,7); use=PulseCore.MemoryAlt.fsti(26,4-26,7)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.MemoryAlt.mem @u0) (Tm_type (U_succ (U_succ (U_succ (U_succ @u0))))))
    :pattern ((PulseCore.MemoryAlt.mem @u0))
    :qid typing_PulseCore.MemoryAlt.mem))
  :named typing_PulseCore.MemoryAlt.mem))
; typing_Tm_abs_383280d54d30f5ced80d26f55bbe449f
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fst(37,44-37,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x0 @x1)
     (Tm_arrow_548dee919eeda916a10d46a6be493b9f @x0))
    :pattern ((Tm_abs_383280d54d30f5ced80d26f55bbe449f @x0 @x1))
    :qid typing_Tm_abs_383280d54d30f5ced80d26f55bbe449f))
  :named typing_Tm_abs_383280d54d30f5ced80d26f55bbe449f))
; typing_Tm_abs_b83a01d9226edc174b26343456c0e93b
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(38,34-38,66); use=PulseCore.KnotInstantiation.fst(38,34-38,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_b83a01d9226edc174b26343456c0e93b @x0 @x1 @x2)
     (Tm_arrow_4c899fe2f51a9dd8931988f50cd09ce7 @x0 @x1))
    :pattern ((Tm_abs_b83a01d9226edc174b26343456c0e93b @x0 @x1 @x2))
    :qid typing_Tm_abs_b83a01d9226edc174b26343456c0e93b))
  :named typing_Tm_abs_b83a01d9226edc174b26343456c0e93b))
(push) ;; push{1
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.map_premem@tok))
  :named @kick_partial_app_913066bbad8a97813ce7a44fdb89824a))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.id @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.id@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.id @u0 @x1))
    :qid @kick_partial_app_9c48e5810f4ce2ad0b927d05f3de16a2))
  :named @kick_partial_app_9c48e5810f4ce2ad0b927d05f3de16a2))
; Encoding query formula : forall (a: Type) (x: PulseCore.KnotInstantiation.premem_ a).
;   (* - Could not prove post-condition *)
;   forall (x: PulseCore.KnotInstantiation.premem_ a).
;     (* - Could not prove post-condition *)
;     forall (b:
;       Prims.squash (PulseCore.KnotInstantiation.map_hogvs PulseCore.IndirectionTheory.id ==
;           PulseCore.IndirectionTheory.id)).
;       PulseCore.KnotInstantiation.map_hogvs PulseCore.IndirectionTheory.id ==
;       PulseCore.IndirectionTheory.id ==>
;       PulseCore.KnotInstantiation.map_premem PulseCore.IndirectionTheory.id x ==
;       PulseCore.IndirectionTheory.id x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_premem_id’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x1 (PulseCore.KnotInstantiation.premem_ @x0)))
      ;; def=PulseCore.KnotInstantiation.fst(52,2-52,77); use=PulseCore.KnotInstantiation.fst(52,2-52,77)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (PulseCore.KnotInstantiation.premem_ @x0))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(52,56-52,77)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Tm_refine_ccd671017f62b43d484fe9e6f26824da @x0))
             ;; def=PulseCore.KnotInstantiation.fst(40,47-40,83); use=PulseCore.KnotInstantiation.fst(52,56-52,68)
             (=
              (PulseCore.KnotInstantiation.map_hogvs
               @x0
               @x0
               (PulseCore.IndirectionTheory.id (U_succ (U_succ (U_succ (U_succ U_zero)))) @x0))
              (PulseCore.IndirectionTheory.id
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (PulseCore.KnotInstantiation.hogvs @x0))))
            ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(52,56-52,77)
            (or
             label_1
             ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(52,56-52,77)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem@tok @x0) @x0)
                (PulseCore.IndirectionTheory.id (U_succ (U_succ (U_succ (U_succ U_zero)))) @x0))
               @x2)
              (ApplyTT
               (ApplyTT
                (PulseCore.IndirectionTheory.id@tok (U_succ (U_succ (U_succ (U_succ U_zero)))))
                (PulseCore.KnotInstantiation.premem_ @x0))
               @x2))))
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

; QUERY ID: (PulseCore.KnotInstantiation.map_premem_id, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_610ab672027a12a03e4b1273d190b8ce (Term Term Term Term Term) Term)
; haseq for Tm_refine_610ab672027a12a03e4b1273d190b8ce
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(45,10-46,40); use=PulseCore.KnotInstantiation.fst(45,10-46,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_610ab672027a12a03e4b1273d190b8ce @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_610ab672027a12a03e4b1273d190b8ce @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_610ab672027a12a03e4b1273d190b8ce))
  :named haseqTm_refine_610ab672027a12a03e4b1273d190b8ce))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(45,10-46,40); use=PulseCore.KnotInstantiation.fst(45,10-46,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_610ab672027a12a03e4b1273d190b8ce @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fst(45,10-46,40); use=PulseCore.KnotInstantiation.fst(45,10-46,40)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (PulseCore.KnotInstantiation.hogvs @x2)
        (PulseCore.KnotInstantiation.hogvs @x3)
        (PulseCore.KnotInstantiation.hogvs @x4)
        (PulseCore.KnotInstantiation.map_hogvs @x3 @x4 @x5)
        (PulseCore.KnotInstantiation.map_hogvs @x2 @x3 @x6))
       (PulseCore.KnotInstantiation.map_hogvs
        @x2
        @x4
        (PulseCore.IndirectionTheory.compose
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         @x2
         @x3
         @x4
         @x5
         @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_610ab672027a12a03e4b1273d190b8ce @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_610ab672027a12a03e4b1273d190b8ce))
  :named refinement_interpretation_Tm_refine_610ab672027a12a03e4b1273d190b8ce))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_hogvs_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(45,10-46,40); use=PulseCore.KnotInstantiation.fst(45,10-46,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_610ab672027a12a03e4b1273d190b8ce @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_610ab672027a12a03e4b1273d190b8ce @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_610ab672027a12a03e4b1273d190b8ce))
  :named refinement_kinding_Tm_refine_610ab672027a12a03e4b1273d190b8ce))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)







(declare-fun Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_kinding_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
      (= (ApplyTT @x2 @x3) (ApplyTT @x4 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named refinement_interpretation_Tm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; haseq for Tm_refine_93485bae8aa169fc1f8442e19db0b2a4
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x0 @x1 @x2))))
    :qid haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
  :named haseqTm_refine_93485bae8aa169fc1f8442e19db0b2a4))
; x: premem_ a -> squash (b x == b x)
(declare-fun Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a (Term Term Term) Term)
; kinding_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,34-37,43); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a @x0 @x1 @x2)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a @x0 @x1 @x2)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a))
  :named kinding_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,34-37,43); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a @x2 @x3 @x4)))
    :qid PulseCore.KnotInstantiation_pre_typing_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a))
  :named PulseCore.KnotInstantiation_pre_typing_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a))
; interpretation_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(37,34-37,43); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a @x1 @x2 @x3))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(37,34-37,43); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.KnotInstantiation.premem_ @x1))
         (HasType (ApplyTT @x0 @x4) (Tm_refine_93485bae8aa169fc1f8442e19db0b2a4 @x2 @x4 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a @x1 @x2 @x3)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a))
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (b2c: (_: b -> c)) (a2b: (_: a -> b)).
;   (* - Could not prove post-condition *)
;   forall (b:
;     FStar.FunctionalExtensionality.restricted_t (PulseCore.KnotInstantiation.premem_ a)
;       (fun _ -> PulseCore.KnotInstantiation.premem_ c)).
;     PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_premem b2c)
;       (PulseCore.KnotInstantiation.map_premem a2b) ==
;     b ==>
;     (forall (b:
;         FStar.FunctionalExtensionality.restricted_t (PulseCore.KnotInstantiation.premem_ a)
;           (fun _ -> PulseCore.KnotInstantiation.premem_ c)).
;         PulseCore.KnotInstantiation.map_premem (PulseCore.IndirectionTheory.compose b2c a2b) == b ==>
;         (forall (x: PulseCore.KnotInstantiation.premem_ a).
;             (* - Could not prove post-condition *)
;             forall (b:
;               Prims.squash (PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_hogvs
;                         b2c)
;                     (PulseCore.KnotInstantiation.map_hogvs a2b) ==
;                   PulseCore.KnotInstantiation.map_hogvs (PulseCore.IndirectionTheory.compose b2c a2b
;                     ))).
;               PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_hogvs b2c)
;                 (PulseCore.KnotInstantiation.map_hogvs a2b) ==
;               PulseCore.KnotInstantiation.map_hogvs (PulseCore.IndirectionTheory.compose b2c a2b) ==>
;               b x == b x) /\
;         (forall (any_result:
;             (x: PulseCore.KnotInstantiation.premem_ a -> Prims.squash (b x == b x)))
;             (any_result: Prims.squash (b == b)).
;             b == b ==>
;             PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_premem b2c)
;               (PulseCore.KnotInstantiation.map_premem a2b) ==
;             PulseCore.KnotInstantiation.map_premem (PulseCore.IndirectionTheory.compose b2c a2b)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_premem_comp’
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
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
       (HasType @x3 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
       (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType
           @x5
           (FStar.FunctionalExtensionality.restricted_t
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (PulseCore.KnotInstantiation.premem_ @x0)
            (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x0 @x2)))
          ;; def=PulseCore.KnotInstantiation.fst(57,6-57,53); use=PulseCore.KnotInstantiation.fst(57,6-57,53)
          (=
           (PulseCore.IndirectionTheory.compose
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (U_succ (U_succ (U_succ (U_succ U_zero))))
            (PulseCore.KnotInstantiation.premem_ @x0)
            (PulseCore.KnotInstantiation.premem_ @x1)
            (PulseCore.KnotInstantiation.premem_ @x2)
            (PulseCore.KnotInstantiation.map_premem @x1 @x2 @x3)
            (PulseCore.KnotInstantiation.map_premem @x0 @x1 @x4))
           @x5))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (FStar.FunctionalExtensionality.restricted_t
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (U_succ (U_succ (U_succ (U_succ U_zero))))
               (PulseCore.KnotInstantiation.premem_ @x0)
               (Tm_abs_383280d54d30f5ced80d26f55bbe449f @x0 @x2)))
             ;; def=PulseCore.KnotInstantiation.fst(58,6-58,40); use=PulseCore.KnotInstantiation.fst(58,6-58,40)
             (=
              (PulseCore.KnotInstantiation.map_premem
               @x0
               @x2
               (PulseCore.IndirectionTheory.compose
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                (U_succ (U_succ (U_succ (U_succ U_zero))))
                @x0
                @x1
                @x2
                @x3
                @x4))
              @x6))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
            (and
             ;; def=PulseCore.KnotInstantiation.fst(57,1-59,53); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (PulseCore.KnotInstantiation.premem_ @x0))
                ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(59,25-59,53)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (Tm_refine_610ab672027a12a03e4b1273d190b8ce @x0 @x1 @x2 @x3 @x4))
                    ;; def=PulseCore.KnotInstantiation.fst(45,10-46,40); use=PulseCore.KnotInstantiation.fst(59,25-59,39)
                    (=
                     (PulseCore.IndirectionTheory.compose
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (PulseCore.KnotInstantiation.hogvs @x0)
                      (PulseCore.KnotInstantiation.hogvs @x1)
                      (PulseCore.KnotInstantiation.hogvs @x2)
                      (PulseCore.KnotInstantiation.map_hogvs @x1 @x2 @x3)
                      (PulseCore.KnotInstantiation.map_hogvs @x0 @x1 @x4))
                     (PulseCore.KnotInstantiation.map_hogvs
                      @x0
                      @x2
                      (PulseCore.IndirectionTheory.compose
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x0
                       @x1
                       @x2
                       @x3
                       @x4))))
                   ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(59,25-59,53)
                   (or
                    label_1
                    ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(59,25-59,53)
                    (= (ApplyTT @x5 @x7) (ApplyTT @x6 @x7))))
                  :qid @query.4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (Tm_arrow_1d25cf74e8a5b1749ef0f0bbcc88c47a @x0 @x5 @x6))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(57,1-59,53)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x5 @x6))
                    ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(59,2-59,7)
                    (= @x5 @x6))
                   ;; def=PulseCore.KnotInstantiation.fst(55,10-56,41); use=PulseCore.KnotInstantiation.fst(59,2-59,53)
                   (or
                    label_2
                    ;; def=PulseCore.KnotInstantiation.fst(55,10-56,41); use=PulseCore.KnotInstantiation.fst(59,2-59,53)
                    (=
                     (PulseCore.IndirectionTheory.compose
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (U_succ (U_succ (U_succ (U_succ U_zero))))
                      (PulseCore.KnotInstantiation.premem_ @x0)
                      (PulseCore.KnotInstantiation.premem_ @x1)
                      (PulseCore.KnotInstantiation.premem_ @x2)
                      (PulseCore.KnotInstantiation.map_premem @x1 @x2 @x3)
                      (PulseCore.KnotInstantiation.map_premem @x0 @x1 @x4))
                     (PulseCore.KnotInstantiation.map_premem
                      @x0
                      @x2
                      (PulseCore.IndirectionTheory.compose
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       (U_succ (U_succ (U_succ (U_succ U_zero))))
                       @x0
                       @x1
                       @x2
                       @x3
                       @x4)))))
                  :qid @query.6)))
               :qid @query.5))))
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

; QUERY ID: (PulseCore.KnotInstantiation.map_premem_comp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; a: Type -> x: premem_ a -> squash (map_premem IT.id == IT.id)
(declare-fun Tm_arrow_fc9eb209c27295904d58f9adb3be7e44 () Term)
(declare-fun Tm_refine_9cd872ea621f3ef8a261eb5af867d032 (Term) Term)
; interpretation_Tm_arrow_fc9eb209c27295904d58f9adb3be7e44
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,21-51,89); use=PulseCore.KnotInstantiation.fst(51,21-51,89)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_fc9eb209c27295904d58f9adb3be7e44)
     (and
      ;; def=PulseCore.KnotInstantiation.fst(51,21-51,89); use=PulseCore.KnotInstantiation.fst(51,21-51,89)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (PulseCore.KnotInstantiation.premem_ @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_fc9eb209c27295904d58f9adb3be7e44.1))
      (IsTotFun @x0)
      ;; def=PulseCore.KnotInstantiation.fst(51,21-51,89); use=PulseCore.KnotInstantiation.fst(51,21-51,89)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_fc9eb209c27295904d58f9adb3be7e44.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_fc9eb209c27295904d58f9adb3be7e44))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_fc9eb209c27295904d58f9adb3be7e44))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_fc9eb209c27295904d58f9adb3be7e44))
; haseq for Tm_refine_9cd872ea621f3ef8a261eb5af867d032
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,50-51,89); use=PulseCore.KnotInstantiation.fst(51,50-51,89)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x0))))
    :qid haseqTm_refine_9cd872ea621f3ef8a261eb5af867d032))
  :named haseqTm_refine_9cd872ea621f3ef8a261eb5af867d032))
; kinding_Tm_arrow_fc9eb209c27295904d58f9adb3be7e44
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_fc9eb209c27295904d58f9adb3be7e44
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_fc9eb209c27295904d58f9adb3be7e44))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,50-51,89); use=PulseCore.KnotInstantiation.fst(51,50-51,89)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fst(51,50-51,89); use=PulseCore.KnotInstantiation.fst(51,50-51,89)
      (=
       (PulseCore.KnotInstantiation.map_premem
        @x2
        @x2
        (PulseCore.IndirectionTheory.id (U_succ (U_succ (U_succ (U_succ U_zero)))) @x2))
       (PulseCore.IndirectionTheory.id
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (PulseCore.KnotInstantiation.premem_ @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x2)))
    :qid refinement_interpretation_Tm_refine_9cd872ea621f3ef8a261eb5af867d032))
  :named refinement_interpretation_Tm_refine_9cd872ea621f3ef8a261eb5af867d032))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,50-51,89); use=PulseCore.KnotInstantiation.fst(51,50-51,89)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9cd872ea621f3ef8a261eb5af867d032))
  :named refinement_kinding_Tm_refine_9cd872ea621f3ef8a261eb5af867d032))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : (forall (a: Type) (x: PulseCore.KnotInstantiation.premem_ a) (x: Prims.unit).
;     PulseCore.KnotInstantiation.map_premem PulseCore.IndirectionTheory.id ==
;     PulseCore.IndirectionTheory.id ==>
;     PulseCore.KnotInstantiation.map_premem PulseCore.IndirectionTheory.id ==
;     PulseCore.IndirectionTheory.id) /\
; (forall (any_result:
;     (a: Type -> x: PulseCore.KnotInstantiation.premem_ a
;         -> Prims.squash (PulseCore.KnotInstantiation.map_premem PulseCore.IndirectionTheory.id ==
;               PulseCore.IndirectionTheory.id)))
;     (a: Type)
;     (b: Type)
;     (c: Type)
;     (b2c: (_: b -> c))
;     (a2b: (_: a -> b))
;     (x: Prims.unit).
;     PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_premem b2c)
;       (PulseCore.KnotInstantiation.map_premem a2b) ==
;     PulseCore.KnotInstantiation.map_premem (PulseCore.IndirectionTheory.compose b2c a2b) ==>
;     PulseCore.IndirectionTheory.compose (PulseCore.KnotInstantiation.map_premem b2c)
;       (PulseCore.KnotInstantiation.map_premem a2b) ==
;     PulseCore.KnotInstantiation.map_premem (PulseCore.IndirectionTheory.compose b2c a2b))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let functor_heap’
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
   ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
   (and
    ;; def=PulseCore.KnotInstantiation.fst(63,12-63,25); use=PulseCore.KnotInstantiation.fst(63,12-63,25)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
        (HasType @x1 (PulseCore.KnotInstantiation.premem_ @x0))
        (HasType @x2 Prims.unit)
        ;; def=PulseCore.KnotInstantiation.fst(51,50-51,89); use=PulseCore.KnotInstantiation.fst(63,12-63,25)
        (=
         (PulseCore.KnotInstantiation.map_premem
          @x0
          @x0
          (PulseCore.IndirectionTheory.id (U_succ (U_succ (U_succ (U_succ U_zero)))) @x0))
         (PulseCore.IndirectionTheory.id
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (PulseCore.KnotInstantiation.premem_ @x0))))
       ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.KnotInstantiation.fst(63,12-63,25)
       (or
        label_1
        ;; def=PulseCore.IndirectionTheory.fsti(25,38-25,65); use=PulseCore.KnotInstantiation.fst(63,12-63,25)
        (=
         (PulseCore.KnotInstantiation.map_premem
          @x0
          @x0
          (PulseCore.IndirectionTheory.id (U_succ (U_succ (U_succ (U_succ U_zero)))) @x0))
         (PulseCore.IndirectionTheory.id
          (U_succ (U_succ (U_succ (U_succ U_zero))))
          (PulseCore.KnotInstantiation.premem_ @x0)))))
      :qid @query))
    ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_arrow_fc9eb209c27295904d58f9adb3be7e44)
       ;; def=PulseCore.KnotInstantiation.fst(64,14-64,29); use=PulseCore.KnotInstantiation.fst(64,14-64,29)
       (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
           (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
           (HasType @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
           (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x2 @x3))
           (HasType @x5 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
           (HasType @x6 Prims.unit)
           ;; def=PulseCore.KnotInstantiation.fst(55,10-56,41); use=PulseCore.KnotInstantiation.fst(64,14-64,29)
           (=
            (PulseCore.IndirectionTheory.compose
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (PulseCore.KnotInstantiation.premem_ @x1)
             (PulseCore.KnotInstantiation.premem_ @x2)
             (PulseCore.KnotInstantiation.premem_ @x3)
             (PulseCore.KnotInstantiation.map_premem @x2 @x3 @x4)
             (PulseCore.KnotInstantiation.map_premem @x1 @x2 @x5))
            (PulseCore.KnotInstantiation.map_premem
             @x1
             @x3
             (PulseCore.IndirectionTheory.compose
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              @x1
              @x2
              @x3
              @x4
              @x5))))
          ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.KnotInstantiation.fst(64,14-64,29)
          (or
           label_2
           ;; def=PulseCore.IndirectionTheory.fsti(27,11-27,68); use=PulseCore.KnotInstantiation.fst(64,14-64,29)
           (=
            (PulseCore.IndirectionTheory.compose
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (U_succ (U_succ (U_succ (U_succ U_zero))))
             (PulseCore.KnotInstantiation.premem_ @x1)
             (PulseCore.KnotInstantiation.premem_ @x2)
             (PulseCore.KnotInstantiation.premem_ @x3)
             (PulseCore.KnotInstantiation.map_premem @x2 @x3 @x4)
             (PulseCore.KnotInstantiation.map_premem @x1 @x2 @x5))
            (PulseCore.KnotInstantiation.map_premem
             @x1
             @x3
             (PulseCore.IndirectionTheory.compose
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              (U_succ (U_succ (U_succ (U_succ U_zero))))
              @x1
              @x2
              @x3
              @x4
              @x5)))))
         :qid @query.2)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.KnotInstantiation.functor_heap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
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
(declare-fun PulseCore.IndirectionTheory.approx (Universe Term Term Term) Term)
; Constructor
(declare-fun PulseCore.IndirectionTheory.functor (Universe Term) Term)
; token
(declare-fun PulseCore.IndirectionTheory.functor@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.knot_t (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.level (Universe Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.predicate (Universe Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok () Term)
(declare-fun PulseCore.KnotInstantiation.approx (Term) Term)
(declare-fun PulseCore.KnotInstantiation.approx@tok () Term)
(declare-fun PulseCore.KnotInstantiation.functor_heap (Dummy_sort) Term)
(declare-fun PulseCore.KnotInstantiation.level_ (Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_premem_comp (Term Term Term Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_premem_comp@tok () Term)
(declare-fun PulseCore.KnotInstantiation.map_premem_id (Term Term) Term)
(declare-fun PulseCore.KnotInstantiation.map_premem_id@tok () Term)
(declare-fun PulseCore.KnotInstantiation.mem_pred () Term)
(declare-fun PulseCore.KnotInstantiation.premem () Term)
(declare-fun Tm_abs_30fc55a790b3f6a237bd353c96838bef (Universe Term Term Term) Term)
(declare-fun Tm_abs_489879e33d44f3d4936acefa7efa4b56 () Term)
(declare-fun Tm_abs_7954fabe7ad8ce9534187762a21a3e20 (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_7dacceec9b80a4b562f73f58324a3336 (Universe Term Term) Term)
(declare-fun Tm_abs_92aa71317b69126d996c767868b3de21 () Term)
(declare-fun Tm_abs_ca06bc290d088d4d30821c54e8f5d170 (Universe Term Term) Term)
; _: predicate ff -> Type
(declare-fun Tm_arrow_2f31a0072a240b4b0a6fa447bb3fd46b (Universe Term Term) Term)
; a: Type -> x: f a -> Prims.squash (fmap id == id)
(declare-fun Tm_arrow_4bf0a631e6491f25079bbdeed29184ea (Universe Term Term) Term)
; _: premem -> Type0
(declare-fun Tm_arrow_71d208da69e8cfea945dbf406ab689bd () Term)
; n: erased nat -> F.restricted_t mem_pred (fun _ -> mem_pred)
(declare-fun Tm_arrow_7ac6f1454590e311e0a1859016011947 () Term)
; _: mem_pred -> Type
(declare-fun Tm_arrow_7fe2824489cdd36821e86c7f738c6372 () Term)
; _: a -> b
(declare-fun Tm_arrow_8e81a3dad3c9c42d7bb21f5574b921c0 (Term Term Universe) Term)
; a: Type -> b: Type -> c: Type -> b2c: (_: b -> c) -> a2b: (_: a -> b)   -> squash (IT.compose (map_premem b2c) (map_premem a2b) == map_premem (IT.compose b2c a2b))
(declare-fun Tm_arrow_90114bd83fdf1a8a168bc87b324acf70 () Term)
; _: knot_t ff -> Type0
(declare-fun Tm_arrow_93e60976dc3b9d2f78dcf83fe0485fc5 (Universe Term Term) Term)
; projectee: premem_ x -> hogvs x
(declare-fun Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2 () Term)
; w: knot_t ff -> Prims.prop
(declare-fun Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 (Universe Term Term) Term)
; a: Type -> b: Type -> c: Type -> b2c: (_: b -> c) -> a2b: (_: a -> b)   -> Prims.squash (compose (fmap b2c) (fmap a2b) == fmap (compose b2c a2b))
(declare-fun Tm_arrow_c9aec3290f0eea723b37d367bf73b34d (Universe Term Term) Term)
; p: predicate ff -> predicate ff
(declare-fun Tm_arrow_da7d3ecb22e48c3dd06f513d0a97025d (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_f3880bd344bb2d8fcbdbac0fdaea2551 (Universe Term) Term)
; _: Type -> Type
(declare-fun Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a (Universe) Term)
(declare-fun Tm_refine_2c4ba7a7d4ea30af40ef5fc44c60fc20 (Universe Term Term Term) Term)
(declare-fun
 Tm_refine_351f0d5ad93e6509a3d87413ecda4c0e
 (Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_908aa41dab529bfb3e303a4b3ba4878e (Term Term Term Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-PulseCore.IndirectionTheory.Mkfunctor ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 158)
  (=
   __@x0
   (PulseCore.IndirectionTheory.Mkfunctor
    (PulseCore.IndirectionTheory.Mkfunctor_@0 __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@f __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap_id __@x0)
    (PulseCore.IndirectionTheory.Mkfunctor_@fmap_comp __@x0)))))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok))
  :named @kick_partial_app_6796c6ac3d485cb9c4e5daaa7b968744))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.functor_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.map_premem_id@tok))
  :named @kick_partial_app_6e0114275c1d400d5beac2c1207d0db9))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.functor_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.map_premem@tok))
  :named @kick_partial_app_913066bbad8a97813ce7a44fdb89824a))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.functor_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.premem_@tok))
  :named @kick_partial_app_bb0ef33b25938f1eb8a7308a0ba85274))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.functor_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.map_premem_comp@tok))
  :named @kick_partial_app_c1485da970acaabe13aafd50a4dce4d8))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(32,33-32,42); use=PulseCore.IndirectionTheory.fsti(38,4-38,10)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.IndirectionTheory.fsti(32,33-32,42); use=PulseCore.IndirectionTheory.fsti(38,4-38,10)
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
; interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(49,26-49,32); use=PulseCore.KnotInstantiation.fsti(49,26-49,36)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_71d208da69e8cfea945dbf406ab689bd)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(49,26-49,32); use=PulseCore.KnotInstantiation.fsti(49,26-49,36)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.premem)
         (HasType (ApplyTT @x0 @x1) (Tm_type U_zero)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
; interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(59,15-59,25); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7ac6f1454590e311e0a1859016011947)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(59,15-59,25); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat))
         (HasType
          (ApplyTT @x0 @x1)
          (FStar.FunctionalExtensionality.restricted_t
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           (U_succ (U_succ (U_succ (U_succ U_zero))))
           PulseCore.KnotInstantiation.mem_pred
           Tm_abs_92aa71317b69126d996c767868b3de21)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7ac6f1454590e311e0a1859016011947))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_7ac6f1454590e311e0a1859016011947))
; interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(59,30-59,38); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7fe2824489cdd36821e86c7f738c6372)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(59,30-59,38); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.mem_pred)
         (HasType (ApplyTT @x0 @x1) (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
; interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(54,21-56,42); use=PulseCore.KnotInstantiation.fst(54,23-56,42)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_90114bd83fdf1a8a168bc87b324acf70)
     (and
      ;; def=PulseCore.KnotInstantiation.fst(54,21-56,42); use=PulseCore.KnotInstantiation.fst(54,23-56,42)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x2 @x3))
          (HasType @x5 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5)
          (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x1 @x2 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4) @x5))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70.1))
      (IsTotFun @x0)
      ;; def=PulseCore.KnotInstantiation.fst(54,21-56,42); use=PulseCore.KnotInstantiation.fst(54,23-56,42)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70.2))
      ;; def=PulseCore.KnotInstantiation.fst(54,21-56,42); use=PulseCore.KnotInstantiation.fst(54,23-56,42)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70.3))
      ;; def=PulseCore.KnotInstantiation.fst(54,21-56,42); use=PulseCore.KnotInstantiation.fst(54,23-56,42)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70.4))
      ;; def=PulseCore.KnotInstantiation.fst(54,21-56,42); use=PulseCore.KnotInstantiation.fst(54,23-56,42)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x3 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) @x4))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70.5))))
    :pattern ((HasTypeZ @x0 Tm_arrow_90114bd83fdf1a8a168bc87b324acf70))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70))
; interpretation_Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(30,10-31,15); use=PulseCore.KnotInstantiation.fst(30,10-31,15)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2)
     (and
      ;; def=PulseCore.KnotInstantiation.fst(30,10-31,15); use=PulseCore.KnotInstantiation.fst(30,10-31,15)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
          (HasType @x2 (PulseCore.KnotInstantiation.premem_ @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) (PulseCore.KnotInstantiation.hogvs @x1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2.1))
      (IsTotFun @x0)
      ;; def=PulseCore.KnotInstantiation.fst(30,10-31,15); use=PulseCore.KnotInstantiation.fst(30,10-31,15)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
         (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 158 (Term_constr_id (PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.IndirectionTheory.Mkfunctor @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_PulseCore.IndirectionTheory.Mkfunctor))
  :named constructor_distinct_PulseCore.IndirectionTheory.Mkfunctor))
; Constructor distinct
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(23,6-23,13); use=PulseCore.IndirectionTheory.fsti(23,6-23,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 135 (Term_constr_id (PulseCore.IndirectionTheory.functor @u0 @x1)))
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
; Equation for PulseCore.KnotInstantiation.approx
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(79,4-79,10); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.approx @x0)
     (PulseCore.IndirectionTheory.approx
      (U_succ (U_succ (U_succ U_zero)))
      PulseCore.KnotInstantiation.premem_@tok
      (PulseCore.KnotInstantiation.functor_heap Dummy_value)
      (FStar.Ghost.reveal U_zero Prims.nat @x0)))
    :pattern ((PulseCore.KnotInstantiation.approx @x0))
    :qid equation_PulseCore.KnotInstantiation.approx))
  :named equation_PulseCore.KnotInstantiation.approx))
; Equation for PulseCore.KnotInstantiation.functor_heap
;;; Fact-ids: Name PulseCore.KnotInstantiation.functor_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(61,4-61,16); use=PulseCore.KnotInstantiation.fst(61,4-61,16)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=PulseCore.KnotInstantiation.fst(61,4-61,16); use=PulseCore.KnotInstantiation.fst(61,4-61,16)
     (PulseCore.KnotInstantiation.functor_heap @u0)
     (PulseCore.IndirectionTheory.Mkfunctor
      (U_succ (U_succ (U_succ U_zero)))
      PulseCore.KnotInstantiation.premem_@tok
      PulseCore.KnotInstantiation.map_premem@tok
      PulseCore.KnotInstantiation.map_premem_id@tok
      PulseCore.KnotInstantiation.map_premem_comp@tok))
    :pattern
     (;; def=PulseCore.KnotInstantiation.fst(61,4-61,16); use=PulseCore.KnotInstantiation.fst(61,4-61,16)
      (PulseCore.KnotInstantiation.functor_heap @u0))
    :qid equation_PulseCore.KnotInstantiation.functor_heap))
  :named equation_PulseCore.KnotInstantiation.functor_heap))
; Equation for PulseCore.KnotInstantiation.level_
;;; Fact-ids: Name PulseCore.KnotInstantiation.level_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(71,4-71,10); use=PulseCore.KnotInstantiation.fst(71,4-71,10)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.level_ @x0)
     (PulseCore.IndirectionTheory.level
      (U_succ (U_succ (U_succ U_zero)))
      PulseCore.KnotInstantiation.premem_@tok
      (PulseCore.KnotInstantiation.functor_heap Dummy_value)
      @x0))
    :pattern ((PulseCore.KnotInstantiation.level_ @x0))
    :qid equation_PulseCore.KnotInstantiation.level_))
  :named equation_PulseCore.KnotInstantiation.level_))
; Equation for PulseCore.KnotInstantiation.map_premem_comp
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(54,4-54,19); use=PulseCore.KnotInstantiation.fst(54,4-54,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.KnotInstantiation.map_premem_comp @x0 @x1 @x2 @x3 @x4) Tm_unit)
    :pattern ((PulseCore.KnotInstantiation.map_premem_comp @x0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.KnotInstantiation.map_premem_comp))
  :named equation_PulseCore.KnotInstantiation.map_premem_comp))
; Equation for PulseCore.KnotInstantiation.map_premem_id
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,4-51,17); use=PulseCore.KnotInstantiation.fst(51,4-51,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (PulseCore.KnotInstantiation.map_premem_id @x0 @x1) Tm_unit)
    :pattern ((PulseCore.KnotInstantiation.map_premem_id @x0 @x1))
    :qid equation_PulseCore.KnotInstantiation.map_premem_id))
  :named equation_PulseCore.KnotInstantiation.map_premem_id))
; Equation for PulseCore.KnotInstantiation.mem_pred
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (=
   PulseCore.KnotInstantiation.mem_pred
   (FStar.FunctionalExtensionality.restricted_t
    (U_succ (U_succ (U_succ (U_succ U_zero))))
    U_zero
    PulseCore.KnotInstantiation.premem
    Tm_abs_489879e33d44f3d4936acefa7efa4b56))
  :named equation_PulseCore.KnotInstantiation.mem_pred))
; Equation for PulseCore.KnotInstantiation.premem
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem; Namespace PulseCore.KnotInstantiation
(assert
 (! (=
   PulseCore.KnotInstantiation.premem
   (PulseCore.IndirectionTheory.knot_t
    (U_succ (U_succ (U_succ U_zero)))
    PulseCore.KnotInstantiation.premem_@tok
    (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
  :named equation_PulseCore.KnotInstantiation.premem))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; fresh token
;;; Fact-ids: Name PulseCore.IndirectionTheory.functor; Namespace PulseCore.IndirectionTheory; Name PulseCore.IndirectionTheory.Mkfunctor; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe))
   (! (= 136 (Term_constr_id (PulseCore.IndirectionTheory.functor@tok @u0)))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(31,2-31,6); use=PulseCore.KnotInstantiation.fst(31,2-31,6)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok
       Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2))
     ;; def=PulseCore.KnotInstantiation.fst(31,2-31,6); use=PulseCore.KnotInstantiation.fst(31,2-31,6)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok @x1) @x2)
        (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x1 @x2))
       :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x1 @x2))
       :qid function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs))
  :named function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(79,4-79,10); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType PulseCore.KnotInstantiation.approx@tok Tm_arrow_7ac6f1454590e311e0a1859016011947))
     ;; def=PulseCore.KnotInstantiation.fst(79,4-79,10); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT PulseCore.KnotInstantiation.approx@tok @x1)
        (PulseCore.KnotInstantiation.approx @x1))
       :pattern ((PulseCore.KnotInstantiation.approx @x1))
       :qid function_token_typing_PulseCore.KnotInstantiation.approx.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.approx@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.approx))
  :named function_token_typing_PulseCore.KnotInstantiation.approx))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(54,4-54,19); use=PulseCore.KnotInstantiation.fst(54,4-54,19)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       PulseCore.KnotInstantiation.map_premem_comp@tok
       Tm_arrow_90114bd83fdf1a8a168bc87b324acf70))
     ;; def=PulseCore.KnotInstantiation.fst(54,4-54,19); use=PulseCore.KnotInstantiation.fst(54,4-54,19)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (=
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem_comp@tok @x1) @x2) @x3)
          @x4)
         @x5)
        (PulseCore.KnotInstantiation.map_premem_comp @x1 @x2 @x3 @x4 @x5))
       :pattern ((PulseCore.KnotInstantiation.map_premem_comp @x1 @x2 @x3 @x4 @x5))
       :qid function_token_typing_PulseCore.KnotInstantiation.map_premem_comp.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.map_premem_comp@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.map_premem_comp))
  :named function_token_typing_PulseCore.KnotInstantiation.map_premem_comp))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,4-51,17); use=PulseCore.KnotInstantiation.fst(51,4-51,17)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       PulseCore.KnotInstantiation.map_premem_id@tok
       Tm_arrow_fc9eb209c27295904d58f9adb3be7e44))
     ;; def=PulseCore.KnotInstantiation.fst(51,4-51,17); use=PulseCore.KnotInstantiation.fst(51,4-51,17)
     (forall ((@x1 Term) (@x2 Term))
      (! (=
        (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem_id@tok @x1) @x2)
        (PulseCore.KnotInstantiation.map_premem_id @x1 @x2))
       :pattern ((PulseCore.KnotInstantiation.map_premem_id @x1 @x2))
       :qid function_token_typing_PulseCore.KnotInstantiation.map_premem_id.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.map_premem_id@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.map_premem_id))
  :named function_token_typing_PulseCore.KnotInstantiation.map_premem_id))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.mem_pred
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.KnotInstantiation.mem_pred))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.premem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.KnotInstantiation.premem))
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
; haseq for Tm_refine_908aa41dab529bfb3e303a4b3ba4878e
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(55,10-56,41); use=PulseCore.KnotInstantiation.fst(55,10-56,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_908aa41dab529bfb3e303a4b3ba4878e))
  :named haseqTm_refine_908aa41dab529bfb3e303a4b3ba4878e))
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
; interpretation_Tm_abs_489879e33d44f3d4936acefa7efa4b56
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fsti(49,33-49,36)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_489879e33d44f3d4936acefa7efa4b56 @x0) Prims.prop)
    :pattern ((ApplyTT Tm_abs_489879e33d44f3d4936acefa7efa4b56 @x0))
    :qid interpretation_Tm_abs_489879e33d44f3d4936acefa7efa4b56))
  :named interpretation_Tm_abs_489879e33d44f3d4936acefa7efa4b56))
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
; interpretation_Tm_abs_92aa71317b69126d996c767868b3de21
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.KnotInstantiation.fsti(59,39-59,42)
  (forall ((@x0 Term))
   (! (= (ApplyTT Tm_abs_92aa71317b69126d996c767868b3de21 @x0) PulseCore.KnotInstantiation.mem_pred)
    :pattern ((ApplyTT Tm_abs_92aa71317b69126d996c767868b3de21 @x0))
    :qid interpretation_Tm_abs_92aa71317b69126d996c767868b3de21))
  :named interpretation_Tm_abs_92aa71317b69126d996c767868b3de21))
; interpretation_Tm_abs_ca06bc290d088d4d30821c54e8f5d170
;;; Fact-ids: Name PulseCore.IndirectionTheory.predicate; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(111,34-111,35); use=PulseCore.IndirectionTheory.fsti(31,49-31,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u1 @x2 @x3) @x0) Prims.prop)
    :pattern ((ApplyTT (Tm_abs_ca06bc290d088d4d30821c54e8f5d170 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_ca06bc290d088d4d30821c54e8f5d170))
  :named interpretation_Tm_abs_ca06bc290d088d4d30821c54e8f5d170))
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
; kinding_Tm_arrow_71d208da69e8cfea945dbf406ab689bd
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_71d208da69e8cfea945dbf406ab689bd
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_71d208da69e8cfea945dbf406ab689bd))
; kinding_Tm_arrow_7ac6f1454590e311e0a1859016011947
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_7ac6f1454590e311e0a1859016011947
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_7ac6f1454590e311e0a1859016011947))
; kinding_Tm_arrow_7fe2824489cdd36821e86c7f738c6372
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_7fe2824489cdd36821e86c7f738c6372
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_7fe2824489cdd36821e86c7f738c6372))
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
; kinding_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_90114bd83fdf1a8a168bc87b324acf70
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_90114bd83fdf1a8a168bc87b324acf70))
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
; kinding_Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2
   (Tm_type (U_succ (U_succ (U_succ (U_succ (U_succ U_zero)))))))
  :named kinding_Tm_arrow_a46d22e0badd24b6d1c3a61ca15f2ef2))
; kinding_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225
;;; Fact-ids: Name PulseCore.IndirectionTheory.approx; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(32,33-32,42); use=PulseCore.IndirectionTheory.fsti(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225 @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225))
  :named kinding_Tm_arrow_b0410ad19e8c3dcb0eebe3c394545225))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(55,10-56,41); use=PulseCore.KnotInstantiation.fst(55,10-56,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fst(55,10-56,41); use=PulseCore.KnotInstantiation.fst(55,10-56,41)
      (=
       (PulseCore.IndirectionTheory.compose
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (PulseCore.KnotInstantiation.premem_ @x2)
        (PulseCore.KnotInstantiation.premem_ @x3)
        (PulseCore.KnotInstantiation.premem_ @x4)
        (PulseCore.KnotInstantiation.map_premem @x3 @x4 @x5)
        (PulseCore.KnotInstantiation.map_premem @x2 @x3 @x6))
       (PulseCore.KnotInstantiation.map_premem
        @x2
        @x4
        (PulseCore.IndirectionTheory.compose
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         (U_succ (U_succ (U_succ (U_succ U_zero))))
         @x2
         @x3
         @x4
         @x5
         @x6)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_908aa41dab529bfb3e303a4b3ba4878e))
  :named refinement_interpretation_Tm_refine_908aa41dab529bfb3e303a4b3ba4878e))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(55,10-56,41); use=PulseCore.KnotInstantiation.fst(55,10-56,41)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_908aa41dab529bfb3e303a4b3ba4878e))
  :named refinement_kinding_Tm_refine_908aa41dab529bfb3e303a4b3ba4878e))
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(31,2-31,6); use=PulseCore.KnotInstantiation.fst(31,2-31,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok @x0) @x1)
     (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs @x0 @x1))
    :pattern
     ((ApplyTT (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok @x0) @x1))
    :qid token_correspondence_PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs))
  :named token_correspondence_PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(79,4-79,10); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0)
     (PulseCore.KnotInstantiation.approx @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.approx@tok @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.approx))
  :named token_correspondence_PulseCore.KnotInstantiation.approx))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(54,4-54,19); use=PulseCore.KnotInstantiation.fst(54,4-54,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem_comp@tok @x0) @x1) @x2)
       @x3)
      @x4)
     (PulseCore.KnotInstantiation.map_premem_comp @x0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem_comp@tok @x0) @x1) @x2)
        @x3)
       @x4))
    :qid token_correspondence_PulseCore.KnotInstantiation.map_premem_comp))
  :named token_correspondence_PulseCore.KnotInstantiation.map_premem_comp))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,4-51,17); use=PulseCore.KnotInstantiation.fst(51,4-51,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem_id@tok @x0) @x1)
     (PulseCore.KnotInstantiation.map_premem_id @x0 @x1))
    :pattern ((ApplyTT (ApplyTT PulseCore.KnotInstantiation.map_premem_id@tok @x0) @x1))
    :qid token_correspondence_PulseCore.KnotInstantiation.map_premem_id))
  :named token_correspondence_PulseCore.KnotInstantiation.map_premem_id))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.knot_t; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(30,4-30,10); use=PulseCore.IndirectionTheory.fsti(30,4-30,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_arrow_ff28d02beb0b5b695708e722fa1d6d5a @u0))
      (HasType @x2 (PulseCore.IndirectionTheory.functor @u0 @x1)))
     (HasType (PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :pattern ((PulseCore.IndirectionTheory.knot_t @u0 @x1 @x2))
    :qid typing_PulseCore.IndirectionTheory.knot_t))
  :named typing_PulseCore.IndirectionTheory.knot_t))
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.level; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(32,4-32,9); use=PulseCore.IndirectionTheory.fsti(32,4-32,9)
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
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(79,4-79,10); use=PulseCore.KnotInstantiation.fst(79,4-79,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
     (HasType
      (PulseCore.KnotInstantiation.approx @x0)
      (FStar.FunctionalExtensionality.restricted_t
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.KnotInstantiation.mem_pred
       Tm_abs_92aa71317b69126d996c767868b3de21)))
    :pattern ((PulseCore.KnotInstantiation.approx @x0))
    :qid typing_PulseCore.KnotInstantiation.approx))
  :named typing_PulseCore.KnotInstantiation.approx))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.functor_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(61,4-61,16); use=PulseCore.KnotInstantiation.fst(61,4-61,16)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (PulseCore.KnotInstantiation.functor_heap @u0)
     (PulseCore.IndirectionTheory.functor
      (U_succ (U_succ (U_succ U_zero)))
      PulseCore.KnotInstantiation.premem_@tok))
    :pattern ((PulseCore.KnotInstantiation.functor_heap @u0))
    :qid typing_PulseCore.KnotInstantiation.functor_heap))
  :named typing_PulseCore.KnotInstantiation.functor_heap))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.level_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(71,4-71,10); use=PulseCore.KnotInstantiation.fst(71,4-71,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.level_ @x0) Prims.nat))
    :pattern ((PulseCore.KnotInstantiation.level_ @x0))
    :qid typing_PulseCore.KnotInstantiation.level_))
  :named typing_PulseCore.KnotInstantiation.level_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_comp; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(54,4-54,19); use=PulseCore.KnotInstantiation.fst(54,4-54,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x2 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x3 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x1 @x2))
      (HasType @x4 (Tm_arrow_e9822f46d009f7c622ed3b52d6adf20d @x0 @x1)))
     (HasType
      (PulseCore.KnotInstantiation.map_premem_comp @x0 @x1 @x2 @x3 @x4)
      (Tm_refine_908aa41dab529bfb3e303a4b3ba4878e @x0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.KnotInstantiation.map_premem_comp @x0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.KnotInstantiation.map_premem_comp))
  :named typing_PulseCore.KnotInstantiation.map_premem_comp))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.map_premem_id; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(51,4-51,17); use=PulseCore.KnotInstantiation.fst(51,4-51,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
      (HasType @x1 (PulseCore.KnotInstantiation.premem_ @x0)))
     (HasType
      (PulseCore.KnotInstantiation.map_premem_id @x0 @x1)
      (Tm_refine_9cd872ea621f3ef8a261eb5af867d032 @x0)))
    :pattern ((PulseCore.KnotInstantiation.map_premem_id @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.map_premem_id))
  :named typing_PulseCore.KnotInstantiation.map_premem_id))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.mem_pred
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.KnotInstantiation.mem_pred))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType PulseCore.KnotInstantiation.premem (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.KnotInstantiation.premem))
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
; typing_Tm_abs_489879e33d44f3d4936acefa7efa4b56
;;; Fact-ids: Name PulseCore.KnotInstantiation.mem_pred; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType Tm_abs_489879e33d44f3d4936acefa7efa4b56 Tm_arrow_71d208da69e8cfea945dbf406ab689bd)
  :named typing_Tm_abs_489879e33d44f3d4936acefa7efa4b56))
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
; typing_Tm_abs_92aa71317b69126d996c767868b3de21
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType Tm_abs_92aa71317b69126d996c767868b3de21 Tm_arrow_7fe2824489cdd36821e86c7f738c6372)
  :named typing_Tm_abs_92aa71317b69126d996c767868b3de21))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.approx@tok))
  :named @kick_partial_app_95e061ccbb60c1fa4755f79de1583f5d))






; Encoding query formula : forall (n: FStar.Ghost.erased Prims.nat)
;   (p: PulseCore.KnotInstantiation.mem_pred)
;   (w: PulseCore.KnotInstantiation.premem).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.approx n p w ==
;         (match PulseCore.KnotInstantiation.level_ w >= n with
;           | true -> Prims.l_False
;           | _ -> p w) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.bool).
;         PulseCore.IndirectionTheory.level w >= n == any_result ==>
;         (forall (k: Prims.pure_post Prims.prop).
;             (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)}
;                 ((match PulseCore.IndirectionTheory.level w >= n with
;                     | true -> Prims.l_False
;                     | _ -> p w) ==
;                   x ==>
;                   (forall (any_result: Prims.prop).
;                       PulseCore.KnotInstantiation.approx n p w ==
;                       (match PulseCore.IndirectionTheory.level w >= n with
;                         | true -> Prims.l_False
;                         | _ -> p w) ==
;                       any_result ==>
;                       (forall (pure_result: Prims.unit).
;                           PulseCore.KnotInstantiation.approx n p w ==
;                           (match PulseCore.IndirectionTheory.level w >= n with
;                             | true -> Prims.l_False
;                             | _ -> p w) ==>
;                           p pure_result))) ==>
;                 k x) ==>
;             (PulseCore.IndirectionTheory.level w >= n == true ==>
;               (forall (any_result: Prims.prop). k any_result)) /\
;             (~(PulseCore.IndirectionTheory.level w >= n = true) ==>
;               (forall (b: Prims.bool).
;                   PulseCore.IndirectionTheory.level w >= n == b ==>
;                   (forall (any_result: Prims.prop). k any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let approx_def’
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
       (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType @x1 PulseCore.KnotInstantiation.mem_pred)
       (HasType @x2 PulseCore.KnotInstantiation.premem))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fsti(61,10-61,66); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fsti(61,10-61,66); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
               (=
                (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0) @x1) @x2)
                (let
                  ((@lb5
                    (Prims.op_GreaterThanOrEqual
                     (PulseCore.KnotInstantiation.level_ @x2)
                     (FStar.Ghost.reveal U_zero Prims.nat @x0))))
                 (ite (= @lb5 (BoxBool true)) Prims.l_False (ApplyTT @x1 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.bool)
             ;; def=PulseCore.KnotInstantiation.fst(81,35-81,50); use=PulseCore.KnotInstantiation.fst(81,35-81,50)
             (=
              (Prims.op_GreaterThanOrEqual
               (PulseCore.IndirectionTheory.level
                (U_succ (U_succ (U_succ U_zero)))
                PulseCore.KnotInstantiation.premem_@tok
                (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                @x2)
               (FStar.Ghost.reveal U_zero Prims.nat @x0))
              @x4))
            ;; def=Prims.fst(368,4-368,99); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Prims.pure_post U_zero Prims.prop))
                ;; def=Prims.fst(368,4-368,99); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                (forall ((@x6 Term))
                 (! (implies
                   (implies
                    ;; def=Prims.fst(160,48-160,49); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                    (=
                     (let
                       ((@lb7
                         (Prims.op_GreaterThanOrEqual
                          (PulseCore.IndirectionTheory.level
                           (U_succ (U_succ (U_succ U_zero)))
                           PulseCore.KnotInstantiation.premem_@tok
                           (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                           @x2)
                          (FStar.Ghost.reveal U_zero Prims.nat @x0))))
                      (ite (= @lb7 (BoxBool true)) Prims.l_False (ApplyTT @x1 @x2)))
                     @x6)
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.prop)
                        ;; def=FStar.Pervasives.fsti(170,17-170,18); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                        (=
                         (Prims.eq2
                          U_zero
                          Prims.prop
                          (ApplyTT
                           (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0) @x1)
                           @x2)
                          (let
                            ((@lb8
                              (Prims.op_GreaterThanOrEqual
                               (PulseCore.IndirectionTheory.level
                                (U_succ (U_succ (U_succ U_zero)))
                                PulseCore.KnotInstantiation.premem_@tok
                                (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                                @x2)
                               (FStar.Ghost.reveal U_zero Prims.nat @x0))))
                           (ite (= @lb8 (BoxBool true)) Prims.l_False (ApplyTT @x1 @x2))))
                         @x7))
                       ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(81,2-81,13)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.unit)
                           ;; def=PulseCore.KnotInstantiation.fst(81,14-81,72); use=PulseCore.KnotInstantiation.fst(81,2-81,13)
                           (=
                            (ApplyTT
                             (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0) @x1)
                             @x2)
                            (let
                              ((@lb9
                                (Prims.op_GreaterThanOrEqual
                                 (PulseCore.IndirectionTheory.level
                                  (U_succ (U_succ (U_succ U_zero)))
                                  PulseCore.KnotInstantiation.premem_@tok
                                  (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                                  @x2)
                                 (FStar.Ghost.reveal U_zero Prims.nat @x0))))
                             (ite (= @lb9 (BoxBool true)) Prims.l_False (ApplyTT @x1 @x2)))))
                          ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(81,2-81,13)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(81,2-81,13)
                           (ApplyTT @x3 @x8)))
                         :qid @query.7)))
                      :qid @query.6)))
                   ;; def=Prims.fst(368,86-368,89); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                    (ApplyTT @x5 @x6)))
                  :weight 0
                  :pattern ((ApplyTT @x5 @x6))
                  :qid @query.5)))
               ;; def=Prims.fst(355,2-355,39); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
               (and
                (implies
                 ;; def=PulseCore.KnotInstantiation.fst(81,35-81,50); use=PulseCore.KnotInstantiation.fst(81,35-81,50)
                 (=
                  (Prims.op_GreaterThanOrEqual
                   (PulseCore.IndirectionTheory.level
                    (U_succ (U_succ (U_succ U_zero)))
                    PulseCore.KnotInstantiation.premem_@tok
                    (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                    @x2)
                   (FStar.Ghost.reveal U_zero Prims.nat @x0))
                  (BoxBool true))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.prop)
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                     (ApplyTT @x5 @x6)))
                   :qid @query.8)))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                 (not
                  ;; def=PulseCore.KnotInstantiation.fst(81,35-81,50); use=PulseCore.KnotInstantiation.fst(81,35-81,50)
                  (=
                   (Prims.op_GreaterThanOrEqual
                    (PulseCore.IndirectionTheory.level
                     (U_succ (U_succ (U_succ U_zero)))
                     PulseCore.KnotInstantiation.premem_@tok
                     (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                     @x2)
                    (FStar.Ghost.reveal U_zero Prims.nat @x0))
                   (BoxBool true)))
                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.bool)
                     ;; def=PulseCore.KnotInstantiation.fst(81,35-81,70); use=PulseCore.KnotInstantiation.fst(81,35-81,70)
                     (=
                      (Prims.op_GreaterThanOrEqual
                       (PulseCore.IndirectionTheory.level
                        (U_succ (U_succ (U_succ U_zero)))
                        PulseCore.KnotInstantiation.premem_@tok
                        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                        @x2)
                       (FStar.Ghost.reveal U_zero Prims.nat @x0))
                      @x6))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Prims.prop)
                       ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(81,2-81,72)
                        (ApplyTT @x5 @x7)))
                      :qid @query.10)))
                   :qid @query.9)))))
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

; QUERY ID: (PulseCore.KnotInstantiation.approx_def, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap (Universe Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.fmap (Universe Term) Term)
(declare-fun PulseCore.IndirectionTheory.fmap@tok (Universe) Term)
(declare-fun PulseCore.IndirectionTheory.pack (Universe Term Term Term Term) Term)
(declare-fun PulseCore.IndirectionTheory.unpack (Universe Term Term Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.Mkpremem2 (Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@current_loc (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@hogs (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@saved_credits (Term) Term)
; Projector
(declare-fun PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok () Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits (Term) Term)
(declare-fun PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap (Term) Term)
(declare-fun PulseCore.KnotInstantiation.hogs_val () Term)
(declare-fun PulseCore.KnotInstantiation.pack (Term Term) Term)
; Constructor
(declare-fun PulseCore.KnotInstantiation.premem2 () Term)
(declare-fun PulseCore.KnotInstantiation.premem_of2 (Term) Term)
(declare-fun PulseCore.KnotInstantiation.read (Term Term) Term)
(declare-fun Tm_abs_566ce572d2ceb3f89b5911518e90ee16 (Universe Term) Term)
(declare-fun Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c () Term)
; _: address -> hogs_val
(declare-fun Tm_arrow_166b970d33733d7c1c08dfc09e6ab729 () Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_2842713b26fbe1d17b7642ff1f5f6879 (Universe Term Term) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_72ca2f966f5cab5dc0749a3cbf52d8fc (Term Term Universe Term) Term)
; projectee: functor f -> _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_7e39aa562748ffcbd32b5c7e9cd479bc (Universe) Term)
; projectee: premem2 -> _: address -> hogs_val
(declare-fun Tm_arrow_c047abefe23a70032795af5b2f744d14 () Term)
; {| projectee: functor f |} -> _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_c878f5c77ba8e4c72f0817a3daa1d4c6 (Universe) Term)
; _: f a -> f b
(declare-fun Tm_arrow_d2770e3e4181cf4f4bdcd8db91cffc04 (Term Term Term Universe) Term)
; {| projectee: functor f |} -> _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_d6ddf9a0276e960de891a5c29337d1dc (Universe Term) Term)
; _: (_: a -> b) -> _: f a -> f b
(declare-fun Tm_arrow_ec06ba009893fc69f2ccfaff4bad0e16 (Universe Term) Term)
; Discriminator definition
(define-fun is-PulseCore.KnotInstantiation.Mkpremem2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 355)
  (=
   __@x0
   (PulseCore.KnotInstantiation.Mkpremem2
    (PulseCore.KnotInstantiation.Mkpremem2_@hogs __@x0)
    (PulseCore.KnotInstantiation.Mkpremem2_@saved_credits __@x0)
    (PulseCore.KnotInstantiation.Mkpremem2_@current_loc __@x0)
    (PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap __@x0)))))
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack_pack; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_80f801a5604f8c8e2bba2e1658373b2e))
  :named @kick_partial_app_80f801a5604f8c8e2bba2e1658373b2e))
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx_def; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.approx@tok))
  :named @kick_partial_app_95e061ccbb60c1fa4755f79de1583f5d))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap_comp; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_968b4f08e98aa757d4367068ccccff43))
  :named @kick_partial_app_968b4f08e98aa757d4367068ccccff43))
; kick_partial_app
;;; Fact-ids: Name PulseCore.IndirectionTheory.fmap_id; Namespace PulseCore.IndirectionTheory
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap@tok @u0) @x1) @x2))
    :pattern ((PulseCore.IndirectionTheory.__proj__Mkfunctor__item__fmap @u0 @x1 @x2))
    :qid @kick_partial_app_ca0417baabb9a4853bdc68aaad079728))
  :named @kick_partial_app_ca0417baabb9a4853bdc68aaad079728))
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
; interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,8-65,27); use=PulseCore.KnotInstantiation.fsti(65,8-65,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(65,8-65,27); use=PulseCore.KnotInstantiation.fsti(65,8-65,27)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x1) PulseCore.KnotInstantiation.hogs_val))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
; interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-65,27); use=PulseCore.KnotInstantiation.fsti(64,10-65,27)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_c047abefe23a70032795af5b2f744d14)
     (and
      ;; def=PulseCore.KnotInstantiation.fsti(64,10-65,27); use=PulseCore.KnotInstantiation.fsti(64,10-65,27)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 PulseCore.KnotInstantiation.premem2)
         (HasType (ApplyTT @x0 @x1) Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
        :pattern ((ApplyTT @x0 @x1))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_c047abefe23a70032795af5b2f744d14))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_c047abefe23a70032795af5b2f744d14))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 355 (Term_constr_id (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3)))
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid constructor_distinct_PulseCore.KnotInstantiation.Mkpremem2))
  :named constructor_distinct_PulseCore.KnotInstantiation.Mkpremem2))
; Constructor distinct
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! (= 347 (Term_constr_id PulseCore.KnotInstantiation.premem2))
  :named constructor_distinct_PulseCore.KnotInstantiation.premem2))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
      PulseCore.KnotInstantiation.premem2)
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729)
      (HasTypeFuel @u0 @x2 (FStar.Ghost.erased U_zero Prims.nat))
      (HasTypeFuel @u0 @x3 Pulse.Lib.Loc.loc_id)
      (HasTypeFuel @u0 @x4 (PulseCore.MemoryAlt.mem U_zero))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
       PulseCore.KnotInstantiation.premem2))
    :qid data_elim_PulseCore.KnotInstantiation.Mkpremem2))
  :named data_elim_PulseCore.KnotInstantiation.Mkpremem2))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Tm_arrow_166b970d33733d7c1c08dfc09e6ab729)
      (HasTypeFuel @u0 @x2 (FStar.Ghost.erased U_zero Prims.nat))
      (HasTypeFuel @u0 @x3 Pulse.Lib.Loc.loc_id)
      (HasTypeFuel @u0 @x4 (PulseCore.MemoryAlt.mem U_zero)))
     (HasTypeFuel
      @u0
      (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
      PulseCore.KnotInstantiation.premem2))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
       PulseCore.KnotInstantiation.premem2))
    :qid data_typing_intro_PulseCore.KnotInstantiation.Mkpremem2@tok))
  :named data_typing_intro_PulseCore.KnotInstantiation.Mkpremem2@tok))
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
; Equation for PulseCore.KnotInstantiation.hogs_val
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! (=
   PulseCore.KnotInstantiation.hogs_val
   (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred))
  :named equation_PulseCore.KnotInstantiation.hogs_val))
; Equation for PulseCore.KnotInstantiation.pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.pack; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(88,4-88,8); use=PulseCore.KnotInstantiation.fst(88,4-88,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.pack @x0 @x1)
     (PulseCore.IndirectionTheory.pack
      (U_succ (U_succ (U_succ U_zero)))
      PulseCore.KnotInstantiation.premem_@tok
      (PulseCore.KnotInstantiation.functor_heap Dummy_value)
      @x0
      (PulseCore.KnotInstantiation.premem_of2 @x1)))
    :pattern ((PulseCore.KnotInstantiation.pack @x0 @x1))
    :qid equation_PulseCore.KnotInstantiation.pack))
  :named equation_PulseCore.KnotInstantiation.pack))
; Equation for PulseCore.KnotInstantiation.premem_of2
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_of2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(83,4-83,14); use=PulseCore.KnotInstantiation.fst(83,4-83,14)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.premem_of2 @x0)
     (PulseCore.KnotInstantiation.Mkpremem_
      PulseCore.KnotInstantiation.mem_pred
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       PulseCore.KnotInstantiation.address
       Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c
       (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0))
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0)
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0)
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0)))
    :pattern ((PulseCore.KnotInstantiation.premem_of2 @x0))
    :qid equation_PulseCore.KnotInstantiation.premem_of2))
  :named equation_PulseCore.KnotInstantiation.premem_of2))
; Equation for PulseCore.KnotInstantiation.read
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(69,4-69,8); use=PulseCore.KnotInstantiation.fst(69,4-69,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.read @x0 @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok
        (PulseCore.IndirectionTheory.predicate
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        @x0))
      @x1))
    :pattern ((PulseCore.KnotInstantiation.read @x0 @x1))
    :qid equation_PulseCore.KnotInstantiation.read))
  :named equation_PulseCore.KnotInstantiation.read))
; inversion axiom
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem2)
     (is-PulseCore.KnotInstantiation.Mkpremem2 @x1))
    :pattern ((HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem2))
    :qid fuel_guarded_inversion_PulseCore.KnotInstantiation.premem2))
  :named fuel_guarded_inversion_PulseCore.KnotInstantiation.premem2))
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
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType
       PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok
       Tm_arrow_c047abefe23a70032795af5b2f744d14))
     ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
     (forall ((@x1 Term))
      (! (=
        (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x1)
        (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x1))
       :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x1))
       :qid function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs.1)))
    :pattern ((ApplyTT @x0 PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok))
    :qid function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
  :named function_token_typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
; function token typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.hogs_val
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_PulseCore.KnotInstantiation.hogs_val))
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
; interpretation_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_of2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=FStar.FunctionalExtensionality.fsti(123,11-123,12); use=PulseCore.KnotInstantiation.fst(84,11-84,15)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c @x0)
     (PulseCore.KnotInstantiation.hogs_val_ PulseCore.KnotInstantiation.mem_pred))
    :pattern ((ApplyTT Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c @x0))
    :qid interpretation_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c))
  :named interpretation_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c))
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.premem2
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_PulseCore.KnotInstantiation.premem2@tok))
; kinding_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_166b970d33733d7c1c08dfc09e6ab729
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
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
; kinding_Tm_arrow_c047abefe23a70032795af5b2f744d14
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   Tm_arrow_c047abefe23a70032795af5b2f744d14
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named kinding_Tm_arrow_c047abefe23a70032795af5b2f744d14))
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
; Lemma: PulseCore.KnotInstantiation.approx_def
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx_def; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.mem_pred)
      (HasType @x2 PulseCore.KnotInstantiation.premem))
     ;; def=PulseCore.KnotInstantiation.fsti(61,10-61,66); use=PulseCore.KnotInstantiation.fst(80,4-80,14)
     (=
      (ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0) @x1) @x2)
      (let
        ((@lb3
          (Prims.op_GreaterThanOrEqual
           (PulseCore.KnotInstantiation.level_ @x2)
           (FStar.Ghost.reveal U_zero Prims.nat @x0))))
       (ite (= @lb3 (BoxBool true)) Prims.l_False (ApplyTT @x1 @x2)))))
    :pattern ((ApplyTT (ApplyTT (ApplyTT PulseCore.KnotInstantiation.approx@tok @x0) @x1) @x2))
    :qid lemma_PulseCore.KnotInstantiation.approx_def))
  :named lemma_PulseCore.KnotInstantiation.approx_def))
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
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(67,2-67,13); use=PulseCore.KnotInstantiation.fsti(67,2-67,13)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@current_loc @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@hogs @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(66,2-66,15); use=PulseCore.KnotInstantiation.fsti(66,2-66,15)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@saved_credits @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
; Projector equation
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(68,2-68,15); use=PulseCore.KnotInstantiation.fsti(68,2-68,15)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0)
     (PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap @x0))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0))
    :qid proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
  :named proj_equation_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@current_loc
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@current_loc))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@hogs
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@hogs))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@saved_credits
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@saved_credits))
; Projection inverse
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap
      (PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((PulseCore.KnotInstantiation.Mkpremem2 @x0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
  :named projection_inverse_PulseCore.KnotInstantiation.Mkpremem2_@timeless_heap))
; subterm ordering
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2; Namespace PulseCore.KnotInstantiation; Name PulseCore.KnotInstantiation.Mkpremem2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(64,10-64,17); use=PulseCore.KnotInstantiation.fsti(64,10-64,17)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
      PulseCore.KnotInstantiation.premem2)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.KnotInstantiation.Mkpremem2 @x1 @x2 @x3 @x4)
       PulseCore.KnotInstantiation.premem2))
    :qid subterm_ordering_PulseCore.KnotInstantiation.Mkpremem2))
  :named subterm_ordering_PulseCore.KnotInstantiation.Mkpremem2))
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
; Name-token correspondence
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x0)
     (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0))
    :pattern ((ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x0))
    :qid token_correspondence_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
  :named token_correspondence_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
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
; free var typing
;;; Fact-ids: Name PulseCore.IndirectionTheory.pack; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(33,4-33,8); use=PulseCore.IndirectionTheory.fsti(33,4-33,8)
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
;;; Fact-ids: Name PulseCore.IndirectionTheory.unpack; Namespace PulseCore.IndirectionTheory
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(34,4-34,10); use=PulseCore.IndirectionTheory.fsti(34,4-34,10)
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
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(67,2-67,13); use=PulseCore.KnotInstantiation.fsti(67,2-67,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0)
      Pulse.Lib.Loc.loc_id))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(65,2-65,6); use=PulseCore.KnotInstantiation.fsti(65,2-65,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0)
      Tm_arrow_166b970d33733d7c1c08dfc09e6ab729))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(66,2-66,15); use=PulseCore.KnotInstantiation.fsti(66,2-66,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0)
      (FStar.Ghost.erased U_zero Prims.nat)))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(68,2-68,15); use=PulseCore.KnotInstantiation.fsti(68,2-68,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0)
      (PulseCore.MemoryAlt.mem U_zero)))
    :pattern ((PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x0))
    :qid typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap))
  :named typing_PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.hogs_val; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType
   PulseCore.KnotInstantiation.hogs_val
   (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_PulseCore.KnotInstantiation.hogs_val))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.pack; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(88,4-88,8); use=PulseCore.KnotInstantiation.fst(88,4-88,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     (HasType (PulseCore.KnotInstantiation.pack @x0 @x1) PulseCore.KnotInstantiation.premem))
    :pattern ((PulseCore.KnotInstantiation.pack @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.pack))
  :named typing_PulseCore.KnotInstantiation.pack))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_of2; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(83,4-83,14); use=PulseCore.KnotInstantiation.fst(83,4-83,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem2)
     (HasType
      (PulseCore.KnotInstantiation.premem_of2 @x0)
      (PulseCore.KnotInstantiation.premem_ PulseCore.KnotInstantiation.mem_pred)))
    :pattern ((PulseCore.KnotInstantiation.premem_of2 @x0))
    :qid typing_PulseCore.KnotInstantiation.premem_of2))
  :named typing_PulseCore.KnotInstantiation.premem_of2))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.read; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(69,4-69,8); use=PulseCore.KnotInstantiation.fst(69,4-69,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.address))
     (HasType (PulseCore.KnotInstantiation.read @x0 @x1) PulseCore.KnotInstantiation.hogs_val))
    :pattern ((PulseCore.KnotInstantiation.read @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.read))
  :named typing_PulseCore.KnotInstantiation.read))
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
; typing_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem_of2; Namespace PulseCore.KnotInstantiation
(assert
 (! (HasType Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c Tm_arrow_0901993f86a11194fb44afbdf232bc68)
  :named typing_Tm_abs_ed95ecce3722d68c0c6949f6b4c1d56c))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
  :named @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
(declare-fun Tm_refine_3a28c8788d6673e95a3def356ce076be (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(93,2-93,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(93,2-93,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.KnotInstantiation.fst(93,2-93,13)
      (=
       (PulseCore.IndirectionTheory.level
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (FStar.Ghost.reveal U_zero Prims.nat @x2))
      ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.KnotInstantiation.fst(93,2-93,13)
      (=
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (PulseCore.IndirectionTheory.fmap@tok (U_succ (U_succ (U_succ U_zero))))
             PulseCore.KnotInstantiation.premem_@tok)
            (PulseCore.KnotInstantiation.functor_heap Dummy_value))
           (PulseCore.IndirectionTheory.predicate
            (U_succ (U_succ (U_succ U_zero)))
            PulseCore.KnotInstantiation.premem_@tok
            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
          (PulseCore.IndirectionTheory.predicate
           (U_succ (U_succ (U_succ U_zero)))
           PulseCore.KnotInstantiation.premem_@tok
           (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
         (PulseCore.IndirectionTheory.approx
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          (FStar.Ghost.reveal U_zero Prims.nat @x2)))
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; haseq for Tm_refine_3a28c8788d6673e95a3def356ce076be
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(93,2-93,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1))))
    :qid haseqTm_refine_3a28c8788d6673e95a3def356ce076be))
  :named haseqTm_refine_3a28c8788d6673e95a3def356ce076be))













; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok))
  :named @kick_partial_app_25f1c5f51da9488902a7c5a2bbf887d2))
; Encoding query formula : forall (n: FStar.Ghost.erased Prims.nat)
;   (x: PulseCore.KnotInstantiation.premem2)
;   (a: PulseCore.KnotInstantiation.address).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.pack n x) a ==
;         PulseCore.KnotInstantiation.map_hogs_val (PulseCore.KnotInstantiation.approx n) (x.hogs a) ==>
;         p pure_result) ==>
;     (forall (b: PulseCore.KnotInstantiation.premem_ PulseCore.KnotInstantiation.mem_pred).
;         PulseCore.KnotInstantiation.premem_of2 x == b ==>
;         (forall (b:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (any_result:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (pure_result: Prims.unit).
;             (PulseCore.KnotInstantiation.map_premem (PulseCore.KnotInstantiation.approx n) b).hogs a ==
;             PulseCore.KnotInstantiation.map_hogs_val (PulseCore.KnotInstantiation.approx n)
;               (b.hogs a) ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let read_pack’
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
       (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType @x1 PulseCore.KnotInstantiation.premem2)
       (HasType @x2 PulseCore.KnotInstantiation.address))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fsti(74,10-74,67); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fsti(74,10-74,67); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
               (=
                (PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.pack @x0 @x1) @x2)
                (PulseCore.KnotInstantiation.map_hogs_val
                 PulseCore.KnotInstantiation.mem_pred
                 PulseCore.KnotInstantiation.mem_pred
                 (PulseCore.KnotInstantiation.approx @x0)
                 (ApplyTT
                  (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x1)
                  @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (PulseCore.KnotInstantiation.premem_ PulseCore.KnotInstantiation.mem_pred))
             ;; def=PulseCore.KnotInstantiation.fst(92,6-92,23); use=PulseCore.KnotInstantiation.fst(92,6-92,23)
             (= (PulseCore.KnotInstantiation.premem_of2 @x1) @x4))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x4))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(91,21-94,88)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x4))
                  ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(94,2-94,13)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.unit)
                      ;; def=PulseCore.KnotInstantiation.fst(94,14-94,88); use=PulseCore.KnotInstantiation.fst(94,2-94,13)
                      (=
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok
                          PulseCore.KnotInstantiation.mem_pred)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             PulseCore.KnotInstantiation.map_premem@tok
                             PulseCore.KnotInstantiation.mem_pred)
                            PulseCore.KnotInstantiation.mem_pred)
                           (PulseCore.KnotInstantiation.approx @x0))
                          @x4))
                        @x2)
                       (PulseCore.KnotInstantiation.map_hogs_val
                        PulseCore.KnotInstantiation.mem_pred
                        PulseCore.KnotInstantiation.mem_pred
                        (PulseCore.KnotInstantiation.approx @x0)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs@tok
                           PulseCore.KnotInstantiation.mem_pred)
                          @x4)
                         @x2))))
                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(94,2-94,13)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(94,2-94,13)
                      (ApplyTT @x3 @x7)))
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

; QUERY ID: (PulseCore.KnotInstantiation.read_pack, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.KnotInstantiation.timeless_heap_of (Term) Term)
; kick_partial_app
;;; Fact-ids: Name PulseCore.KnotInstantiation.read_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (Valid (ApplyTT __uu__PartialApp PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok))
  :named @kick_partial_app_25f1c5f51da9488902a7c5a2bbf887d2))
; Equation for PulseCore.KnotInstantiation.timeless_heap_of
;;; Fact-ids: Name PulseCore.KnotInstantiation.timeless_heap_of; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(77,4-77,20); use=PulseCore.KnotInstantiation.fst(77,4-77,20)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.timeless_heap_of @x0)
     (PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap
      (PulseCore.IndirectionTheory.predicate
       (U_succ (U_succ (U_succ U_zero)))
       PulseCore.KnotInstantiation.premem_@tok
       (PulseCore.KnotInstantiation.functor_heap Dummy_value))
      (PulseCore.IndirectionTheory.unpack
       (U_succ (U_succ (U_succ U_zero)))
       PulseCore.KnotInstantiation.premem_@tok
       (PulseCore.KnotInstantiation.functor_heap Dummy_value)
       @x0)))
    :pattern ((PulseCore.KnotInstantiation.timeless_heap_of @x0))
    :qid equation_PulseCore.KnotInstantiation.timeless_heap_of))
  :named equation_PulseCore.KnotInstantiation.timeless_heap_of))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.timeless_heap_of; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(77,4-77,20); use=PulseCore.KnotInstantiation.fst(77,4-77,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.timeless_heap_of @x0) (PulseCore.MemoryAlt.mem U_zero)))
    :pattern ((PulseCore.KnotInstantiation.timeless_heap_of @x0))
    :qid typing_PulseCore.KnotInstantiation.timeless_heap_of))
  :named typing_PulseCore.KnotInstantiation.timeless_heap_of))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)









; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
  :named @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
(declare-fun Tm_refine_3a28c8788d6673e95a3def356ce076be (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(97,5-97,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(97,5-97,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.KnotInstantiation.fst(97,5-97,16)
      (=
       (PulseCore.IndirectionTheory.level
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (FStar.Ghost.reveal U_zero Prims.nat @x2))
      ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.KnotInstantiation.fst(97,5-97,16)
      (=
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (PulseCore.IndirectionTheory.fmap@tok (U_succ (U_succ (U_succ U_zero))))
             PulseCore.KnotInstantiation.premem_@tok)
            (PulseCore.KnotInstantiation.functor_heap Dummy_value))
           (PulseCore.IndirectionTheory.predicate
            (U_succ (U_succ (U_succ U_zero)))
            PulseCore.KnotInstantiation.premem_@tok
            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
          (PulseCore.IndirectionTheory.predicate
           (U_succ (U_succ (U_succ U_zero)))
           PulseCore.KnotInstantiation.premem_@tok
           (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
         (PulseCore.IndirectionTheory.approx
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          (FStar.Ghost.reveal U_zero Prims.nat @x2)))
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; haseq for Tm_refine_3a28c8788d6673e95a3def356ce076be
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(97,5-97,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1))))
    :qid haseqTm_refine_3a28c8788d6673e95a3def356ce076be))
  :named haseqTm_refine_3a28c8788d6673e95a3def356ce076be))
















; Encoding query formula : forall (n: FStar.Ghost.erased Prims.nat) (x: PulseCore.KnotInstantiation.premem2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack n x) ==
;         x.timeless_heap ==>
;         p pure_result) ==>
;     (forall (b:
;         PulseCore.KnotInstantiation.premem_ (PulseCore.IndirectionTheory.predicate PulseCore.KnotInstantiation.functor_heap
;             )).
;         PulseCore.KnotInstantiation.premem_of2 x == b ==>
;         (forall (b:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (any_result:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (pure_result: Prims.unit).
;             (PulseCore.KnotInstantiation.map_premem (PulseCore.IndirectionTheory.approx n) b)
;               .timeless_heap ==
;             b.timeless_heap ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let timeless_heap_of_pack’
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
       (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType @x1 PulseCore.KnotInstantiation.premem2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fsti(77,10-77,58); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fsti(77,10-77,58); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
               (=
                (PulseCore.KnotInstantiation.timeless_heap_of
                 (PulseCore.KnotInstantiation.pack @x0 @x1))
                (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x1))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType
              @x3
              (PulseCore.KnotInstantiation.premem_
               (PulseCore.IndirectionTheory.predicate
                (U_succ (U_succ (U_succ U_zero)))
                PulseCore.KnotInstantiation.premem_@tok
                (PulseCore.KnotInstantiation.functor_heap Dummy_value))))
             ;; def=PulseCore.KnotInstantiation.fst(96,6-96,60); use=PulseCore.KnotInstantiation.fst(96,6-96,60)
             (= (PulseCore.KnotInstantiation.premem_of2 @x1) @x3))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x3))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(95,31-98,96)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x3))
                  ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(98,2-98,13)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=PulseCore.KnotInstantiation.fst(98,14-98,96); use=PulseCore.KnotInstantiation.fst(98,2-98,13)
                      (=
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            PulseCore.KnotInstantiation.map_premem@tok
                            (PulseCore.IndirectionTheory.predicate
                             (U_succ (U_succ (U_succ U_zero)))
                             PulseCore.KnotInstantiation.premem_@tok
                             (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
                           (PulseCore.IndirectionTheory.predicate
                            (U_succ (U_succ (U_succ U_zero)))
                            PulseCore.KnotInstantiation.premem_@tok
                            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
                          (PulseCore.IndirectionTheory.approx
                           (U_succ (U_succ (U_succ U_zero)))
                           PulseCore.KnotInstantiation.premem_@tok
                           (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                           (FStar.Ghost.reveal U_zero Prims.nat @x0)))
                         @x3))
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        @x3)))
                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(98,2-98,13)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(98,2-98,13)
                      (ApplyTT @x2 @x6)))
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

; QUERY ID: (PulseCore.KnotInstantiation.timeless_heap_of_pack, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.KnotInstantiation.credits_ (Term) Term)
; Equation for PulseCore.KnotInstantiation.credits_
;;; Fact-ids: Name PulseCore.KnotInstantiation.credits_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(73,4-73,12); use=PulseCore.KnotInstantiation.fst(73,4-73,12)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.credits_ @x0)
     (FStar.Ghost.reveal
      U_zero
      Prims.nat
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits
       (PulseCore.IndirectionTheory.predicate
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value))
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        @x0))))
    :pattern ((PulseCore.KnotInstantiation.credits_ @x0))
    :qid equation_PulseCore.KnotInstantiation.credits_))
  :named equation_PulseCore.KnotInstantiation.credits_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.credits_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(73,4-73,12); use=PulseCore.KnotInstantiation.fst(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.credits_ @x0) Prims.nat))
    :pattern ((PulseCore.KnotInstantiation.credits_ @x0))
    :qid typing_PulseCore.KnotInstantiation.credits_))
  :named typing_PulseCore.KnotInstantiation.credits_))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)









; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
  :named @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
(declare-fun Tm_refine_3a28c8788d6673e95a3def356ce076be (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(101,5-101,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(101,5-101,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.KnotInstantiation.fst(101,5-101,16)
      (=
       (PulseCore.IndirectionTheory.level
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (FStar.Ghost.reveal U_zero Prims.nat @x2))
      ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.KnotInstantiation.fst(101,5-101,16)
      (=
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (PulseCore.IndirectionTheory.fmap@tok (U_succ (U_succ (U_succ U_zero))))
             PulseCore.KnotInstantiation.premem_@tok)
            (PulseCore.KnotInstantiation.functor_heap Dummy_value))
           (PulseCore.IndirectionTheory.predicate
            (U_succ (U_succ (U_succ U_zero)))
            PulseCore.KnotInstantiation.premem_@tok
            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
          (PulseCore.IndirectionTheory.predicate
           (U_succ (U_succ (U_succ U_zero)))
           PulseCore.KnotInstantiation.premem_@tok
           (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
         (PulseCore.IndirectionTheory.approx
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          (FStar.Ghost.reveal U_zero Prims.nat @x2)))
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; haseq for Tm_refine_3a28c8788d6673e95a3def356ce076be
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(101,5-101,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1))))
    :qid haseqTm_refine_3a28c8788d6673e95a3def356ce076be))
  :named haseqTm_refine_3a28c8788d6673e95a3def356ce076be))
















; Encoding query formula : forall (n: FStar.Ghost.erased Prims.nat) (x: PulseCore.KnotInstantiation.premem2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack n x) ==
;         x.saved_credits ==>
;         p pure_result) ==>
;     (forall (b:
;         PulseCore.KnotInstantiation.premem_ (PulseCore.IndirectionTheory.predicate PulseCore.KnotInstantiation.functor_heap
;             )).
;         PulseCore.KnotInstantiation.premem_of2 x == b ==>
;         (forall (b:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (any_result:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (pure_result: Prims.unit).
;             (PulseCore.KnotInstantiation.map_premem (PulseCore.IndirectionTheory.approx n) b)
;               .saved_credits ==
;             b.saved_credits ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let credits_pack’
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
       (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType @x1 PulseCore.KnotInstantiation.premem2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fsti(80,10-80,57); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fsti(80,10-80,57); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
               (=
                (PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack @x0 @x1))
                (FStar.Ghost.reveal
                 U_zero
                 Prims.nat
                 (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType
              @x3
              (PulseCore.KnotInstantiation.premem_
               (PulseCore.IndirectionTheory.predicate
                (U_succ (U_succ (U_succ U_zero)))
                PulseCore.KnotInstantiation.premem_@tok
                (PulseCore.KnotInstantiation.functor_heap Dummy_value))))
             ;; def=PulseCore.KnotInstantiation.fst(100,6-100,60); use=PulseCore.KnotInstantiation.fst(100,6-100,60)
             (= (PulseCore.KnotInstantiation.premem_of2 @x1) @x3))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x3))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(99,22-102,96)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x3))
                  ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(102,2-102,13)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=PulseCore.KnotInstantiation.fst(102,14-102,96); use=PulseCore.KnotInstantiation.fst(102,2-102,13)
                      (=
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            PulseCore.KnotInstantiation.map_premem@tok
                            (PulseCore.IndirectionTheory.predicate
                             (U_succ (U_succ (U_succ U_zero)))
                             PulseCore.KnotInstantiation.premem_@tok
                             (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
                           (PulseCore.IndirectionTheory.predicate
                            (U_succ (U_succ (U_succ U_zero)))
                            PulseCore.KnotInstantiation.premem_@tok
                            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
                          (PulseCore.IndirectionTheory.approx
                           (U_succ (U_succ (U_succ U_zero)))
                           PulseCore.KnotInstantiation.premem_@tok
                           (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                           (FStar.Ghost.reveal U_zero Prims.nat @x0)))
                         @x3))
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        @x3)))
                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(102,2-102,13)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(102,2-102,13)
                      (ApplyTT @x2 @x6)))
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

; QUERY ID: (PulseCore.KnotInstantiation.credits_pack, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.KnotInstantiation.current_loc_ (Term) Term)
; Equation for PulseCore.KnotInstantiation.current_loc_
;;; Fact-ids: Name PulseCore.KnotInstantiation.current_loc_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(75,4-75,16); use=PulseCore.KnotInstantiation.fst(75,4-75,16)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.current_loc_ @x0)
     (PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc
      (PulseCore.IndirectionTheory.predicate
       (U_succ (U_succ (U_succ U_zero)))
       PulseCore.KnotInstantiation.premem_@tok
       (PulseCore.KnotInstantiation.functor_heap Dummy_value))
      (PulseCore.IndirectionTheory.unpack
       (U_succ (U_succ (U_succ U_zero)))
       PulseCore.KnotInstantiation.premem_@tok
       (PulseCore.KnotInstantiation.functor_heap Dummy_value)
       @x0)))
    :pattern ((PulseCore.KnotInstantiation.current_loc_ @x0))
    :qid equation_PulseCore.KnotInstantiation.current_loc_))
  :named equation_PulseCore.KnotInstantiation.current_loc_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.current_loc_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(75,4-75,16); use=PulseCore.KnotInstantiation.fst(75,4-75,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.current_loc_ @x0) Pulse.Lib.Loc.loc_id))
    :pattern ((PulseCore.KnotInstantiation.current_loc_ @x0))
    :qid typing_PulseCore.KnotInstantiation.current_loc_))
  :named typing_PulseCore.KnotInstantiation.current_loc_))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)









; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
  :named @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
(declare-fun Tm_refine_3a28c8788d6673e95a3def356ce076be (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(105,5-105,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_kinding_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(105,5-105,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.KnotInstantiation.fst(105,5-105,16)
      (=
       (PulseCore.IndirectionTheory.level
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (FStar.Ghost.reveal U_zero Prims.nat @x2))
      ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.KnotInstantiation.fst(105,5-105,16)
      (=
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         @x3))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (PulseCore.IndirectionTheory.fmap@tok (U_succ (U_succ (U_succ U_zero))))
             PulseCore.KnotInstantiation.premem_@tok)
            (PulseCore.KnotInstantiation.functor_heap Dummy_value))
           (PulseCore.IndirectionTheory.predicate
            (U_succ (U_succ (U_succ U_zero)))
            PulseCore.KnotInstantiation.premem_@tok
            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
          (PulseCore.IndirectionTheory.predicate
           (U_succ (U_succ (U_succ U_zero)))
           PulseCore.KnotInstantiation.premem_@tok
           (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
         (PulseCore.IndirectionTheory.approx
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          (FStar.Ghost.reveal U_zero Prims.nat @x2)))
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
  :named refinement_interpretation_Tm_refine_3a28c8788d6673e95a3def356ce076be))
; haseq for Tm_refine_3a28c8788d6673e95a3def356ce076be
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(105,5-105,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x1))))
    :qid haseqTm_refine_3a28c8788d6673e95a3def356ce076be))
  :named haseqTm_refine_3a28c8788d6673e95a3def356ce076be))
















; Encoding query formula : forall (n: FStar.Ghost.erased Prims.nat) (x: PulseCore.KnotInstantiation.premem2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.current_loc_ (PulseCore.KnotInstantiation.pack n x) ==
;         x.current_loc ==>
;         p pure_result) ==>
;     (forall (b:
;         PulseCore.KnotInstantiation.premem_ (PulseCore.IndirectionTheory.predicate PulseCore.KnotInstantiation.functor_heap
;             )).
;         PulseCore.KnotInstantiation.premem_of2 x == b ==>
;         (forall (b:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (any_result:
;             Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n b) ==
;                 n /\
;                 PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n b) ==
;                 PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n) b))
;             (pure_result: Prims.unit).
;             (PulseCore.KnotInstantiation.map_premem (PulseCore.IndirectionTheory.approx n) b)
;               .current_loc ==
;             b.current_loc ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let current_loc_pack’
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
       (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType @x1 PulseCore.KnotInstantiation.premem2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fsti(83,10-83,59); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fsti(83,10-83,59); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
               (=
                (PulseCore.KnotInstantiation.current_loc_ (PulseCore.KnotInstantiation.pack @x0 @x1))
                (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x1))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType
              @x3
              (PulseCore.KnotInstantiation.premem_
               (PulseCore.IndirectionTheory.predicate
                (U_succ (U_succ (U_succ U_zero)))
                PulseCore.KnotInstantiation.premem_@tok
                (PulseCore.KnotInstantiation.functor_heap Dummy_value))))
             ;; def=PulseCore.KnotInstantiation.fst(104,6-104,60); use=PulseCore.KnotInstantiation.fst(104,6-104,60)
             (= (PulseCore.KnotInstantiation.premem_of2 @x1) @x3))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x3))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(103,26-106,92)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Tm_refine_3a28c8788d6673e95a3def356ce076be @x0 @x3))
                  ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(106,2-106,13)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=PulseCore.KnotInstantiation.fst(106,14-106,92); use=PulseCore.KnotInstantiation.fst(106,2-106,13)
                      (=
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            PulseCore.KnotInstantiation.map_premem@tok
                            (PulseCore.IndirectionTheory.predicate
                             (U_succ (U_succ (U_succ U_zero)))
                             PulseCore.KnotInstantiation.premem_@tok
                             (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
                           (PulseCore.IndirectionTheory.predicate
                            (U_succ (U_succ (U_succ U_zero)))
                            PulseCore.KnotInstantiation.premem_@tok
                            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
                          (PulseCore.IndirectionTheory.approx
                           (U_succ (U_succ (U_succ U_zero)))
                           PulseCore.KnotInstantiation.premem_@tok
                           (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                           (FStar.Ghost.reveal U_zero Prims.nat @x0)))
                         @x3))
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        @x3)))
                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(106,2-106,13)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(106,2-106,13)
                      (ApplyTT @x2 @x6)))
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

; QUERY ID: (PulseCore.KnotInstantiation.current_loc_pack, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
  :named @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
(declare-fun Tm_refine_649d97c45d19f098b9bfafd594e1effb (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(108,2-108,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_649d97c45d19f098b9bfafd594e1effb))
  :named refinement_kinding_Tm_refine_649d97c45d19f098b9bfafd594e1effb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(108,2-108,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.KnotInstantiation.fst(108,2-108,13)
      (=
       (PulseCore.IndirectionTheory.level
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         (PulseCore.KnotInstantiation.premem_of2 @x3)))
       (FStar.Ghost.reveal U_zero Prims.nat @x2))
      ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.KnotInstantiation.fst(108,2-108,13)
      (=
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2
         (PulseCore.KnotInstantiation.premem_of2 @x3)))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (PulseCore.IndirectionTheory.fmap@tok (U_succ (U_succ (U_succ U_zero))))
             PulseCore.KnotInstantiation.premem_@tok)
            (PulseCore.KnotInstantiation.functor_heap Dummy_value))
           (PulseCore.IndirectionTheory.predicate
            (U_succ (U_succ (U_succ U_zero)))
            PulseCore.KnotInstantiation.premem_@tok
            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
          (PulseCore.IndirectionTheory.predicate
           (U_succ (U_succ (U_succ U_zero)))
           PulseCore.KnotInstantiation.premem_@tok
           (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
         (PulseCore.IndirectionTheory.approx
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          (FStar.Ghost.reveal U_zero Prims.nat @x2)))
        (PulseCore.KnotInstantiation.premem_of2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_649d97c45d19f098b9bfafd594e1effb))
  :named refinement_interpretation_Tm_refine_649d97c45d19f098b9bfafd594e1effb))
; haseq for Tm_refine_649d97c45d19f098b9bfafd594e1effb
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(108,2-108,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x0 @x1))))
    :qid haseqTm_refine_649d97c45d19f098b9bfafd594e1effb))
  :named haseqTm_refine_649d97c45d19f098b9bfafd594e1effb))










; Encoding query formula : forall (n: FStar.Ghost.erased Prims.nat) (x: PulseCore.KnotInstantiation.premem2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.pack n x) == n ==>
;         p pure_result) ==>
;     (forall (b:
;         Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n
;                   (PulseCore.KnotInstantiation.premem_of2 x)) ==
;             n /\
;             PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n
;                   (PulseCore.KnotInstantiation.premem_of2 x)) ==
;             PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n)
;               (PulseCore.KnotInstantiation.premem_of2 x)))
;         (any_result:
;         Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack n
;                   (PulseCore.KnotInstantiation.premem_of2 x)) ==
;             n /\
;             PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack n
;                   (PulseCore.KnotInstantiation.premem_of2 x)) ==
;             PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx n)
;               (PulseCore.KnotInstantiation.premem_of2 x))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let level_pack’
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
       (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType @x1 PulseCore.KnotInstantiation.premem2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fsti(86,10-86,41); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fsti(86,10-86,41); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
               (=
                (PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.pack @x0 @x1))
                (FStar.Ghost.reveal U_zero Prims.nat @x0))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_649d97c45d19f098b9bfafd594e1effb @x0 @x1))
               ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(108,2-108,30)
                (ApplyTT @x2 @x4)))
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

; QUERY ID: (PulseCore.KnotInstantiation.level_pack, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_dac27530727627b13bf61293e0c41069 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(89,25-89,178); use=PulseCore.KnotInstantiation.fst(110,4-110,11)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_refine_dac27530727627b13bf61293e0c41069 @x0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_dac27530727627b13bf61293e0c41069 @x0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_dac27530727627b13bf61293e0c41069))
  :named refinement_kinding_Tm_refine_dac27530727627b13bf61293e0c41069))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(89,25-89,178); use=PulseCore.KnotInstantiation.fst(110,4-110,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dac27530727627b13bf61293e0c41069 @x2))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem)
      ;; def=PulseCore.KnotInstantiation.fsti(89,39-89,61); use=PulseCore.KnotInstantiation.fst(110,4-110,11)
      (= (PulseCore.KnotInstantiation.level_ @x2) (PulseCore.KnotInstantiation.level_ @x1))
      ;; def=PulseCore.KnotInstantiation.fsti(89,65-89,91); use=PulseCore.KnotInstantiation.fst(110,4-110,11)
      (= (PulseCore.KnotInstantiation.credits_ @x2) (PulseCore.KnotInstantiation.credits_ @x1))
      ;; def=PulseCore.KnotInstantiation.fsti(89,95-89,129); use=PulseCore.KnotInstantiation.fst(110,4-110,11)
      (=
       (PulseCore.KnotInstantiation.current_loc_ @x2)
       (PulseCore.KnotInstantiation.current_loc_ @x1))
      ;; def=PulseCore.KnotInstantiation.fsti(89,133-89,175); use=PulseCore.KnotInstantiation.fst(110,4-110,11)
      (=
       (PulseCore.KnotInstantiation.timeless_heap_of @x2)
       (PulseCore.KnotInstantiation.timeless_heap_of @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dac27530727627b13bf61293e0c41069 @x2)))
    :qid refinement_interpretation_Tm_refine_dac27530727627b13bf61293e0c41069))
  :named refinement_interpretation_Tm_refine_dac27530727627b13bf61293e0c41069))
; haseq for Tm_refine_dac27530727627b13bf61293e0c41069
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(89,25-89,178); use=PulseCore.KnotInstantiation.fst(110,4-110,11)
  (forall ((@x0 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_dac27530727627b13bf61293e0c41069 @x0)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.KnotInstantiation.premem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_dac27530727627b13bf61293e0c41069 @x0))))
    :qid haseqTm_refine_dac27530727627b13bf61293e0c41069))
  :named haseqTm_refine_dac27530727627b13bf61293e0c41069))
(declare-fun Tm_refine_ee65b0779d0f8474c49072d4af8559a3 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(111,30-111,54); use=PulseCore.KnotInstantiation.fst(111,30-111,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ee65b0779d0f8474c49072d4af8559a3 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ee65b0779d0f8474c49072d4af8559a3 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ee65b0779d0f8474c49072d4af8559a3))
  :named refinement_kinding_Tm_refine_ee65b0779d0f8474c49072d4af8559a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(111,30-111,54); use=PulseCore.KnotInstantiation.fst(111,30-111,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ee65b0779d0f8474c49072d4af8559a3 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fst(111,30-111,54); use=PulseCore.KnotInstantiation.fst(111,30-111,54)
      (= (PulseCore.KnotInstantiation.read @x2 @x3) (PulseCore.KnotInstantiation.read @x4 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ee65b0779d0f8474c49072d4af8559a3 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ee65b0779d0f8474c49072d4af8559a3))
  :named refinement_interpretation_Tm_refine_ee65b0779d0f8474c49072d4af8559a3))
; haseq for Tm_refine_ee65b0779d0f8474c49072d4af8559a3
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(111,30-111,54); use=PulseCore.KnotInstantiation.fst(111,30-111,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ee65b0779d0f8474c49072d4af8559a3 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ee65b0779d0f8474c49072d4af8559a3 @x0 @x1 @x2))))
    :qid haseqTm_refine_ee65b0779d0f8474c49072d4af8559a3))
  :named haseqTm_refine_ee65b0779d0f8474c49072d4af8559a3))
; a: address -> squash (read w1 a == read w2 a)
(declare-fun Tm_arrow_dd9bf638af852e14e92f2fd053909add (Term Term) Term)
; kinding_Tm_arrow_dd9bf638af852e14e92f2fd053909add
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(111,12-111,54); use=PulseCore.KnotInstantiation.fst(111,12-111,54)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_dd9bf638af852e14e92f2fd053909add @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_dd9bf638af852e14e92f2fd053909add @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_dd9bf638af852e14e92f2fd053909add))
  :named kinding_Tm_arrow_dd9bf638af852e14e92f2fd053909add))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(111,12-111,54); use=PulseCore.KnotInstantiation.fst(111,12-111,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dd9bf638af852e14e92f2fd053909add @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dd9bf638af852e14e92f2fd053909add @x2 @x3)))
    :qid PulseCore.KnotInstantiation_pre_typing_Tm_arrow_dd9bf638af852e14e92f2fd053909add))
  :named PulseCore.KnotInstantiation_pre_typing_Tm_arrow_dd9bf638af852e14e92f2fd053909add))
; interpretation_Tm_arrow_dd9bf638af852e14e92f2fd053909add
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(111,12-111,54); use=PulseCore.KnotInstantiation.fst(111,12-111,54)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dd9bf638af852e14e92f2fd053909add @x1 @x2))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(111,12-111,54); use=PulseCore.KnotInstantiation.fst(111,12-111,54)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.KnotInstantiation.address)
         (HasType (ApplyTT @x0 @x3) (Tm_refine_ee65b0779d0f8474c49072d4af8559a3 @x1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_dd9bf638af852e14e92f2fd053909add.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dd9bf638af852e14e92f2fd053909add @x1 @x2)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_dd9bf638af852e14e92f2fd053909add))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_dd9bf638af852e14e92f2fd053909add))



(declare-fun Tm_refine_e865b04341088407bfb95de8fd16b9b4 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(112,2-112,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
  :named refinement_kinding_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(112,2-112,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(112,2-112,13)
      (=
       (PulseCore.IndirectionTheory.pack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (FStar.Ghost.hide
         U_zero
         Prims.nat
         (PulseCore.IndirectionTheory.level
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          @x2))
        (PulseCore.IndirectionTheory.unpack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x2)))
    :qid refinement_interpretation_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
  :named refinement_interpretation_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
; haseq for Tm_refine_e865b04341088407bfb95de8fd16b9b4
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(112,2-112,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0))))
    :qid haseqTm_refine_e865b04341088407bfb95de8fd16b9b4))
  :named haseqTm_refine_e865b04341088407bfb95de8fd16b9b4))
















(declare-fun Tm_refine_843e1621786d34872992eed1d76b3d57 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(114,2-114,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_843e1621786d34872992eed1d76b3d57 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_843e1621786d34872992eed1d76b3d57 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_843e1621786d34872992eed1d76b3d57))
  :named refinement_kinding_Tm_refine_843e1621786d34872992eed1d76b3d57))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(114,2-114,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_843e1621786d34872992eed1d76b3d57 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(114,2-114,7)
      (=
       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs
        (PulseCore.IndirectionTheory.predicate
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
        (PulseCore.IndirectionTheory.unpack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2))
       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs
        (PulseCore.IndirectionTheory.predicate
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
        (PulseCore.IndirectionTheory.unpack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_843e1621786d34872992eed1d76b3d57 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_843e1621786d34872992eed1d76b3d57))
  :named refinement_interpretation_Tm_refine_843e1621786d34872992eed1d76b3d57))
; haseq for Tm_refine_843e1621786d34872992eed1d76b3d57
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(114,2-114,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_843e1621786d34872992eed1d76b3d57 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_843e1621786d34872992eed1d76b3d57 @x0 @x1))))
    :qid haseqTm_refine_843e1621786d34872992eed1d76b3d57))
  :named haseqTm_refine_843e1621786d34872992eed1d76b3d57))




; Encoding query formula : forall (w1: PulseCore.KnotInstantiation.premem)
;   (w2:
;   PulseCore.KnotInstantiation.premem
;     { PulseCore.KnotInstantiation.level_ w1 == PulseCore.KnotInstantiation.level_ w2 /\
;       PulseCore.KnotInstantiation.credits_ w1 == PulseCore.KnotInstantiation.credits_ w2 /\
;       PulseCore.KnotInstantiation.current_loc_ w1 == PulseCore.KnotInstantiation.current_loc_ w2 /\
;       PulseCore.KnotInstantiation.timeless_heap_of w1 ==
;       PulseCore.KnotInstantiation.timeless_heap_of w2 })
;   (h:
;   (a: PulseCore.KnotInstantiation.address
;       -> Prims.squash (PulseCore.KnotInstantiation.read w1 a ==
;             PulseCore.KnotInstantiation.read w2 a))).
;   (* - Could not prove post-condition *)
;   forall (b:
;     Prims.squash (PulseCore.IndirectionTheory.pack (PulseCore.IndirectionTheory.level w1)
;           (PulseCore.IndirectionTheory.unpack w1) ==
;         w1))
;     (any_result:
;     Prims.squash (PulseCore.IndirectionTheory.pack (PulseCore.IndirectionTheory.level w1)
;           (PulseCore.IndirectionTheory.unpack w1) ==
;         w1))
;     (b:
;     Prims.squash (PulseCore.IndirectionTheory.pack (PulseCore.IndirectionTheory.level w2)
;           (PulseCore.IndirectionTheory.unpack w2) ==
;         w2))
;     (any_result:
;     Prims.squash (PulseCore.IndirectionTheory.pack (PulseCore.IndirectionTheory.level w2)
;           (PulseCore.IndirectionTheory.unpack w2) ==
;         w2))
;     (b:
;     Prims.squash ((PulseCore.IndirectionTheory.unpack w1).hogs ==
;         (PulseCore.IndirectionTheory.unpack w2).hogs)).
;     (PulseCore.IndirectionTheory.unpack w1).hogs == (PulseCore.IndirectionTheory.unpack w2).hogs ==>
;     w1 == w2
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_ext’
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
       (HasType @x0 PulseCore.KnotInstantiation.premem)
       (HasType @x1 (Tm_refine_dac27530727627b13bf61293e0c41069 @x0))
       (HasType @x2 (Tm_arrow_dd9bf638af852e14e92f2fd053909add @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(112,2-114,60)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(112,2-114,60)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0))
            ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(112,2-114,60)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x1))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(112,2-114,60)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x1))
                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(112,2-114,60)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Tm_refine_843e1621786d34872992eed1d76b3d57 @x0 @x1))
                      ;; def=PulseCore.KnotInstantiation.fsti(44,74-44,82); use=PulseCore.KnotInstantiation.fst(114,2-114,7)
                      (=
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        (PulseCore.IndirectionTheory.unpack
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                         @x0))
                       (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs
                        (PulseCore.IndirectionTheory.predicate
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value))
                        (PulseCore.IndirectionTheory.unpack
                         (U_succ (U_succ (U_succ U_zero)))
                         PulseCore.KnotInstantiation.premem_@tok
                         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
                         @x1))))
                     ;; def=PulseCore.KnotInstantiation.fst(111,66-111,76); use=PulseCore.KnotInstantiation.fst(114,2-114,60)
                     (or
                      label_1
                      ;; def=PulseCore.KnotInstantiation.fst(111,66-111,76); use=PulseCore.KnotInstantiation.fst(114,2-114,60)
                      (= @x0 @x1)))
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

; QUERY ID: (PulseCore.KnotInstantiation.mem_ext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ddf411903966bf2752b797841fbff173 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(116,57-116,71); use=PulseCore.KnotInstantiation.fst(116,57-116,71)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ddf411903966bf2752b797841fbff173 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ddf411903966bf2752b797841fbff173 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddf411903966bf2752b797841fbff173))
  :named refinement_kinding_Tm_refine_ddf411903966bf2752b797841fbff173))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(116,57-116,71); use=PulseCore.KnotInstantiation.fst(116,57-116,71)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddf411903966bf2752b797841fbff173 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.KnotInstantiation.fst(116,57-116,71); use=PulseCore.KnotInstantiation.fst(116,57-116,71)
      (iff
       ;; def=PulseCore.KnotInstantiation.fst(116,58-116,61); use=PulseCore.KnotInstantiation.fst(116,58-116,61)
       (Valid
        ;; def=PulseCore.KnotInstantiation.fst(116,58-116,61); use=PulseCore.KnotInstantiation.fst(116,58-116,61)
        (ApplyTT @x2 @x3))
       ;; def=PulseCore.KnotInstantiation.fst(116,67-116,70); use=PulseCore.KnotInstantiation.fst(116,67-116,70)
       (Valid
        ;; def=PulseCore.KnotInstantiation.fst(116,67-116,70); use=PulseCore.KnotInstantiation.fst(116,67-116,70)
        (ApplyTT @x4 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddf411903966bf2752b797841fbff173 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ddf411903966bf2752b797841fbff173))
  :named refinement_interpretation_Tm_refine_ddf411903966bf2752b797841fbff173))
; haseq for Tm_refine_ddf411903966bf2752b797841fbff173
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(116,57-116,71); use=PulseCore.KnotInstantiation.fst(116,57-116,71)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddf411903966bf2752b797841fbff173 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ddf411903966bf2752b797841fbff173 @x0 @x1 @x2))))
    :qid haseqTm_refine_ddf411903966bf2752b797841fbff173))
  :named haseqTm_refine_ddf411903966bf2752b797841fbff173))
; w: premem -> squash (f w <==> g w)
(declare-fun Tm_arrow_86add9f25c6ead73471b937553de6a47 (Term Term) Term)
; kinding_Tm_arrow_86add9f25c6ead73471b937553de6a47
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(116,40-116,71); use=PulseCore.KnotInstantiation.fst(116,40-116,71)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_86add9f25c6ead73471b937553de6a47 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_86add9f25c6ead73471b937553de6a47 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_86add9f25c6ead73471b937553de6a47))
  :named kinding_Tm_arrow_86add9f25c6ead73471b937553de6a47))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(116,40-116,71); use=PulseCore.KnotInstantiation.fst(116,40-116,71)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_86add9f25c6ead73471b937553de6a47 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_86add9f25c6ead73471b937553de6a47 @x2 @x3)))
    :qid PulseCore.KnotInstantiation_pre_typing_Tm_arrow_86add9f25c6ead73471b937553de6a47))
  :named PulseCore.KnotInstantiation_pre_typing_Tm_arrow_86add9f25c6ead73471b937553de6a47))
; interpretation_Tm_arrow_86add9f25c6ead73471b937553de6a47
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(116,40-116,71); use=PulseCore.KnotInstantiation.fst(116,40-116,71)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_86add9f25c6ead73471b937553de6a47 @x1 @x2))
     (and
      ;; def=PulseCore.KnotInstantiation.fst(116,40-116,71); use=PulseCore.KnotInstantiation.fst(116,40-116,71)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.KnotInstantiation.premem)
         (HasType (ApplyTT @x0 @x3) (Tm_refine_ddf411903966bf2752b797841fbff173 @x1 @x3 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_86add9f25c6ead73471b937553de6a47.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_86add9f25c6ead73471b937553de6a47 @x1 @x2)))
    :qid PulseCore.KnotInstantiation_interpretation_Tm_arrow_86add9f25c6ead73471b937553de6a47))
  :named PulseCore.KnotInstantiation_interpretation_Tm_arrow_86add9f25c6ead73471b937553de6a47))


; Encoding query formula : forall (f: PulseCore.KnotInstantiation.mem_pred)
;   (g: PulseCore.KnotInstantiation.mem_pred)
;   (h: (w: PulseCore.KnotInstantiation.premem -> Prims.squash (f w <==> g w))).
;   (* - Could not prove post-condition *)
;   forall (w: PulseCore.KnotInstantiation.premem).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.squash (f w <==> g w))
;       (any_result: Prims.squash (f w <==> g w))
;       (pure_result: Prims.unit).
;       ((f w <==> g w) <==> f w == g w) ==> f w == g w
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mem_pred_ext’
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
       (HasType @x0 PulseCore.KnotInstantiation.mem_pred)
       (HasType @x1 PulseCore.KnotInstantiation.mem_pred)
       (HasType @x2 (Tm_arrow_86add9f25c6ead73471b937553de6a47 @x0 @x1)))
      ;; def=PulseCore.KnotInstantiation.fst(117,2-119,49); use=PulseCore.KnotInstantiation.fst(117,2-119,49)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 PulseCore.KnotInstantiation.premem)
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(118,4-119,49)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_ddf411903966bf2752b797841fbff173 @x0 @x3 @x1))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(118,4-119,49)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_ddf411903966bf2752b797841fbff173 @x0 @x3 @x1))
               ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Prims.unit)
                   ;; def=FStar.PropositionalExtensionality.fst(41,20-41,50); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
                   (iff
                    ;; def=FStar.PropositionalExtensionality.fst(41,21-41,33); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
                    (iff
                     ;; def=PulseCore.KnotInstantiation.fst(119,38-119,43); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
                     (Valid
                      ;; def=PulseCore.KnotInstantiation.fst(119,38-119,43); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
                      (ApplyTT @x0 @x3))
                     ;; def=PulseCore.KnotInstantiation.fst(119,44-119,49); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
                     (Valid
                      ;; def=PulseCore.KnotInstantiation.fst(119,44-119,49); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
                      (ApplyTT @x1 @x3)))
                    ;; def=FStar.PropositionalExtensionality.fst(41,39-41,49); use=PulseCore.KnotInstantiation.fst(119,32-119,37)
                    (= (ApplyTT @x0 @x3) (ApplyTT @x1 @x3))))
                  ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(119,4-119,49)
                  (or
                   label_1
                   ;; def=PulseCore.KnotInstantiation.fsti(44,50-44,62); use=PulseCore.KnotInstantiation.fst(119,4-119,49)
                   (= (ApplyTT @x0 @x3) (ApplyTT @x1 @x3))))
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

; QUERY ID: (PulseCore.KnotInstantiation.mem_pred_ext, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_e865b04341088407bfb95de8fd16b9b4 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(122,2-122,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
  :named refinement_kinding_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(122,2-122,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(122,2-122,13)
      (=
       (PulseCore.IndirectionTheory.pack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (FStar.Ghost.hide
         U_zero
         Prims.nat
         (PulseCore.IndirectionTheory.level
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          @x2))
        (PulseCore.IndirectionTheory.unpack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2))
       @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x2)))
    :qid refinement_interpretation_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
  :named refinement_interpretation_Tm_refine_e865b04341088407bfb95de8fd16b9b4))
; haseq for Tm_refine_e865b04341088407bfb95de8fd16b9b4
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(40,60-40,92); use=PulseCore.KnotInstantiation.fst(122,2-122,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0))))
    :qid haseqTm_refine_e865b04341088407bfb95de8fd16b9b4))
  :named haseqTm_refine_e865b04341088407bfb95de8fd16b9b4))















; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.IndirectionTheory.fmap @u0 @x1)
     (ApplyTT (PulseCore.IndirectionTheory.fmap@tok @u0) @x1))
    :pattern ((PulseCore.IndirectionTheory.fmap @u0 @x1))
    :qid @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
  :named @kick_partial_app_525d98cffdf6facb7edf0c40f1c0f59a))
(declare-fun Tm_refine_2177bddf490715754a07540a794ac6cd (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(123,5-123,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2177bddf490715754a07540a794ac6cd @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2177bddf490715754a07540a794ac6cd @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2177bddf490715754a07540a794ac6cd))
  :named refinement_kinding_Tm_refine_2177bddf490715754a07540a794ac6cd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(123,5-123,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2177bddf490715754a07540a794ac6cd @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=PulseCore.IndirectionTheory.fsti(42,10-42,31); use=PulseCore.KnotInstantiation.fst(123,5-123,16)
      (=
       (PulseCore.IndirectionTheory.level
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         (FStar.Ghost.hide U_zero Prims.nat (PulseCore.KnotInstantiation.level_ @x2))
         (PulseCore.IndirectionTheory.unpack
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          @x2)))
       (PulseCore.KnotInstantiation.level_ @x2))
      ;; def=PulseCore.IndirectionTheory.fsti(42,35-42,82); use=PulseCore.KnotInstantiation.fst(123,5-123,16)
      (=
       (PulseCore.IndirectionTheory.unpack
        (U_succ (U_succ (U_succ U_zero)))
        PulseCore.KnotInstantiation.premem_@tok
        (PulseCore.KnotInstantiation.functor_heap Dummy_value)
        (PulseCore.IndirectionTheory.pack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         (FStar.Ghost.hide U_zero Prims.nat (PulseCore.KnotInstantiation.level_ @x2))
         (PulseCore.IndirectionTheory.unpack
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          @x2)))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (PulseCore.IndirectionTheory.fmap@tok (U_succ (U_succ (U_succ U_zero))))
             PulseCore.KnotInstantiation.premem_@tok)
            (PulseCore.KnotInstantiation.functor_heap Dummy_value))
           (PulseCore.IndirectionTheory.predicate
            (U_succ (U_succ (U_succ U_zero)))
            PulseCore.KnotInstantiation.premem_@tok
            (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
          (PulseCore.IndirectionTheory.predicate
           (U_succ (U_succ (U_succ U_zero)))
           PulseCore.KnotInstantiation.premem_@tok
           (PulseCore.KnotInstantiation.functor_heap Dummy_value)))
         (PulseCore.IndirectionTheory.approx
          (U_succ (U_succ (U_succ U_zero)))
          PulseCore.KnotInstantiation.premem_@tok
          (PulseCore.KnotInstantiation.functor_heap Dummy_value)
          (PulseCore.KnotInstantiation.level_ @x2)))
        (PulseCore.IndirectionTheory.unpack
         (U_succ (U_succ (U_succ U_zero)))
         PulseCore.KnotInstantiation.premem_@tok
         (PulseCore.KnotInstantiation.functor_heap Dummy_value)
         @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2177bddf490715754a07540a794ac6cd @x2)))
    :qid refinement_interpretation_Tm_refine_2177bddf490715754a07540a794ac6cd))
  :named refinement_interpretation_Tm_refine_2177bddf490715754a07540a794ac6cd))
; haseq for Tm_refine_2177bddf490715754a07540a794ac6cd
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.IndirectionTheory.fsti(42,9-42,83); use=PulseCore.KnotInstantiation.fst(123,5-123,16)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2177bddf490715754a07540a794ac6cd @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2177bddf490715754a07540a794ac6cd @x0))))
    :qid haseqTm_refine_2177bddf490715754a07540a794ac6cd))
  :named haseqTm_refine_2177bddf490715754a07540a794ac6cd))













; Encoding query formula : forall (m: PulseCore.KnotInstantiation.premem) (a: PulseCore.KnotInstantiation.address).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.map_hogs_val (PulseCore.KnotInstantiation.approx (PulseCore.KnotInstantiation.level_
;                   m))
;           (PulseCore.KnotInstantiation.read m a) ==
;         PulseCore.KnotInstantiation.read m a ==>
;         p pure_result) ==>
;     (forall (b:
;         Prims.squash (PulseCore.IndirectionTheory.pack (PulseCore.IndirectionTheory.level m)
;               (PulseCore.IndirectionTheory.unpack m) ==
;             m))
;         (any_result:
;         Prims.squash (PulseCore.IndirectionTheory.pack (PulseCore.IndirectionTheory.level m)
;               (PulseCore.IndirectionTheory.unpack m) ==
;             m))
;         (b:
;         Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack (PulseCore.KnotInstantiation.level_
;                       m)
;                   (PulseCore.IndirectionTheory.unpack m)) ==
;             PulseCore.KnotInstantiation.level_ m /\
;             PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack (PulseCore.KnotInstantiation.level_
;                       m)
;                   (PulseCore.IndirectionTheory.unpack m)) ==
;             PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx (PulseCore.KnotInstantiation.level_
;                       m))
;               (PulseCore.IndirectionTheory.unpack m)))
;         (any_result:
;         Prims.squash (PulseCore.IndirectionTheory.level (PulseCore.IndirectionTheory.pack (PulseCore.KnotInstantiation.level_
;                       m)
;                   (PulseCore.IndirectionTheory.unpack m)) ==
;             PulseCore.KnotInstantiation.level_ m /\
;             PulseCore.IndirectionTheory.unpack (PulseCore.IndirectionTheory.pack (PulseCore.KnotInstantiation.level_
;                       m)
;                   (PulseCore.IndirectionTheory.unpack m)) ==
;             PulseCore.IndirectionTheory.fmap (PulseCore.IndirectionTheory.approx (PulseCore.KnotInstantiation.level_
;                       m))
;               (PulseCore.IndirectionTheory.unpack m))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let approx_read’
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
       (HasType @x0 PulseCore.KnotInstantiation.premem)
       (HasType @x1 PulseCore.KnotInstantiation.address))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fsti(95,10-95,67); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fsti(95,10-95,67); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
               (=
                (PulseCore.KnotInstantiation.map_hogs_val
                 PulseCore.KnotInstantiation.mem_pred
                 PulseCore.KnotInstantiation.mem_pred
                 (PulseCore.KnotInstantiation.approx
                  (FStar.Ghost.hide U_zero Prims.nat (PulseCore.KnotInstantiation.level_ @x0)))
                 (PulseCore.KnotInstantiation.read @x0 @x1))
                (PulseCore.KnotInstantiation.read @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
         (forall ((@x3 Term))
          (! (implies
            (HasType @x3 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (Tm_refine_e865b04341088407bfb95de8fd16b9b4 @x0))
               ;; def=Prims.fst(381,28-381,49); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (Tm_refine_2177bddf490715754a07540a794ac6cd @x0))
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType @x6 (Tm_refine_2177bddf490715754a07540a794ac6cd @x0))
                     ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=PulseCore.KnotInstantiation.fst(122,2-123,41)
                      (ApplyTT @x2 @x6)))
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

; QUERY ID: (PulseCore.KnotInstantiation.approx_read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.KnotInstantiation.premem2of_ (Term) Term)
(declare-fun PulseCore.KnotInstantiation.unpack (Term) Term)
; Equation for PulseCore.KnotInstantiation.premem2of_
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2of_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(85,4-85,14); use=PulseCore.KnotInstantiation.fst(85,4-85,14)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.premem2of_ @x0)
     (PulseCore.KnotInstantiation.Mkpremem2
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__hogs
       PulseCore.KnotInstantiation.mem_pred
       @x0)
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__saved_credits
       PulseCore.KnotInstantiation.mem_pred
       @x0)
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__current_loc
       PulseCore.KnotInstantiation.mem_pred
       @x0)
      (PulseCore.KnotInstantiation.__proj__Mkpremem___item__timeless_heap
       PulseCore.KnotInstantiation.mem_pred
       @x0)))
    :pattern ((PulseCore.KnotInstantiation.premem2of_ @x0))
    :qid equation_PulseCore.KnotInstantiation.premem2of_))
  :named equation_PulseCore.KnotInstantiation.premem2of_))
; Equation for PulseCore.KnotInstantiation.unpack
;;; Fact-ids: Name PulseCore.KnotInstantiation.unpack; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(89,4-89,10); use=PulseCore.KnotInstantiation.fst(89,4-89,10)
  (forall ((@x0 Term))
   (! (=
     (PulseCore.KnotInstantiation.unpack @x0)
     (PulseCore.KnotInstantiation.premem2of_
      (PulseCore.IndirectionTheory.unpack
       (U_succ (U_succ (U_succ U_zero)))
       PulseCore.KnotInstantiation.premem_@tok
       (PulseCore.KnotInstantiation.functor_heap Dummy_value)
       @x0)))
    :pattern ((PulseCore.KnotInstantiation.unpack @x0))
    :qid equation_PulseCore.KnotInstantiation.unpack))
  :named equation_PulseCore.KnotInstantiation.unpack))
; Lemma: PulseCore.KnotInstantiation.credits_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.credits_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(80,10-80,57); use=PulseCore.KnotInstantiation.fst(99,4-99,16)
     (=
      (PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack @x0 @x1))
      (FStar.Ghost.reveal
       U_zero
       Prims.nat
       (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__saved_credits @x1))))
    :pattern ((PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.credits_pack))
  :named lemma_PulseCore.KnotInstantiation.credits_pack))
; Lemma: PulseCore.KnotInstantiation.current_loc_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.current_loc_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(83,10-83,59); use=PulseCore.KnotInstantiation.fst(103,4-103,20)
     (=
      (PulseCore.KnotInstantiation.current_loc_ (PulseCore.KnotInstantiation.pack @x0 @x1))
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__current_loc @x1)))
    :pattern ((PulseCore.KnotInstantiation.current_loc_ (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.current_loc_pack))
  :named lemma_PulseCore.KnotInstantiation.current_loc_pack))
; Lemma: PulseCore.KnotInstantiation.level_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.level_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(86,10-86,41); use=PulseCore.KnotInstantiation.fst(107,4-107,14)
     (=
      (PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.pack @x0 @x1))
      (FStar.Ghost.reveal U_zero Prims.nat @x0)))
    :pattern ((PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.level_pack))
  :named lemma_PulseCore.KnotInstantiation.level_pack))
; Lemma: PulseCore.KnotInstantiation.timeless_heap_of_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.timeless_heap_of_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2))
     ;; def=PulseCore.KnotInstantiation.fsti(77,10-77,58); use=PulseCore.KnotInstantiation.fst(95,4-95,25)
     (=
      (PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack @x0 @x1))
      (PulseCore.KnotInstantiation.__proj__Mkpremem2__item__timeless_heap @x1)))
    :pattern
     ((PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack @x0 @x1)))
    :qid lemma_PulseCore.KnotInstantiation.timeless_heap_of_pack))
  :named lemma_PulseCore.KnotInstantiation.timeless_heap_of_pack))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.premem2of_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(85,4-85,14); use=PulseCore.KnotInstantiation.fst(85,4-85,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (PulseCore.KnotInstantiation.premem_ PulseCore.KnotInstantiation.mem_pred))
     (HasType (PulseCore.KnotInstantiation.premem2of_ @x0) PulseCore.KnotInstantiation.premem2))
    :pattern ((PulseCore.KnotInstantiation.premem2of_ @x0))
    :qid typing_PulseCore.KnotInstantiation.premem2of_))
  :named typing_PulseCore.KnotInstantiation.premem2of_))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.unpack; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(89,4-89,10); use=PulseCore.KnotInstantiation.fst(89,4-89,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 PulseCore.KnotInstantiation.premem)
     (HasType (PulseCore.KnotInstantiation.unpack @x0) PulseCore.KnotInstantiation.premem2))
    :pattern ((PulseCore.KnotInstantiation.unpack @x0))
    :qid typing_PulseCore.KnotInstantiation.unpack))
  :named typing_PulseCore.KnotInstantiation.unpack))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: PulseCore.KnotInstantiation.premem) (n: FStar.Ghost.erased Prims.nat).
;   PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack n
;         (PulseCore.KnotInstantiation.unpack m)) ==
;   PulseCore.KnotInstantiation.credits_ m /\
;   PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack n
;         (PulseCore.KnotInstantiation.unpack m)) ==
;   PulseCore.KnotInstantiation.timeless_heap_of m /\
;   (PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack n
;           (PulseCore.KnotInstantiation.unpack m)) ==
;     PulseCore.KnotInstantiation.credits_ m /\
;     PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack n
;           (PulseCore.KnotInstantiation.unpack m)) ==
;     PulseCore.KnotInstantiation.timeless_heap_of m ==>
;     PulseCore.KnotInstantiation.credits_ (PulseCore.KnotInstantiation.pack n
;           (PulseCore.KnotInstantiation.unpack m)) ==
;     PulseCore.KnotInstantiation.credits_ m /\
;     PulseCore.KnotInstantiation.current_loc_ (PulseCore.KnotInstantiation.pack n
;           (PulseCore.KnotInstantiation.unpack m)) ==
;     PulseCore.KnotInstantiation.current_loc_ m /\
;     PulseCore.KnotInstantiation.timeless_heap_of (PulseCore.KnotInstantiation.pack n
;           (PulseCore.KnotInstantiation.unpack m)) ==
;     PulseCore.KnotInstantiation.timeless_heap_of m /\
;     PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.pack n
;           (PulseCore.KnotInstantiation.unpack m)) ==
;     n)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let age_to_’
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
       (HasType @x0 PulseCore.KnotInstantiation.premem)
       (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat)))
      ;; def=PulseCore.KnotInstantiation.fst(127,2-127,19); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
      (and
       ;; def=PulseCore.KnotInstantiation.fst(126,15-126,39); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
       (or
        label_1
        ;; def=PulseCore.KnotInstantiation.fst(126,15-126,39); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
        (=
         (PulseCore.KnotInstantiation.credits_
          (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
         (PulseCore.KnotInstantiation.credits_ @x0)))
       ;; def=PulseCore.KnotInstantiation.fst(126,43-126,83); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
       (or
        label_2
        ;; def=PulseCore.KnotInstantiation.fst(126,43-126,83); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
        (=
         (PulseCore.KnotInstantiation.timeless_heap_of
          (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
         (PulseCore.KnotInstantiation.timeless_heap_of @x0)))
       (implies
        ;; def=PulseCore.KnotInstantiation.fst(126,15-126,83); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
        (and
         ;; def=PulseCore.KnotInstantiation.fst(126,15-126,39); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
         (=
          (PulseCore.KnotInstantiation.credits_
           (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
          (PulseCore.KnotInstantiation.credits_ @x0))
         ;; def=PulseCore.KnotInstantiation.fst(126,43-126,83); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
         (=
          (PulseCore.KnotInstantiation.timeless_heap_of
           (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
          (PulseCore.KnotInstantiation.timeless_heap_of @x0)))
        ;; def=PulseCore.KnotInstantiation.fsti(99,15-99,143); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
        (and
         ;; def=PulseCore.KnotInstantiation.fsti(99,15-99,39); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
         (or
          label_3
          ;; def=PulseCore.KnotInstantiation.fsti(99,15-99,39); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
          (=
           (PulseCore.KnotInstantiation.credits_
            (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
           (PulseCore.KnotInstantiation.credits_ @x0)))
         ;; def=PulseCore.KnotInstantiation.fsti(99,43-99,75); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
         (or
          label_4
          ;; def=PulseCore.KnotInstantiation.fsti(99,43-99,75); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
          (=
           (PulseCore.KnotInstantiation.current_loc_
            (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
           (PulseCore.KnotInstantiation.current_loc_ @x0)))
         ;; def=PulseCore.KnotInstantiation.fsti(99,79-99,119); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
         (or
          label_5
          ;; def=PulseCore.KnotInstantiation.fsti(99,79-99,119); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
          (=
           (PulseCore.KnotInstantiation.timeless_heap_of
            (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
           (PulseCore.KnotInstantiation.timeless_heap_of @x0)))
         ;; def=PulseCore.KnotInstantiation.fsti(99,123-99,143); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
         (or
          label_6
          ;; def=PulseCore.KnotInstantiation.fsti(99,123-99,143); use=PulseCore.KnotInstantiation.fst(127,2-127,19)
          (=
           (PulseCore.KnotInstantiation.level_
            (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
           (FStar.Ghost.reveal U_zero Prims.nat @x1)))))))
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

; QUERY ID: (PulseCore.KnotInstantiation.age_to_, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.KnotInstantiation.age_to_ (Term Term) Term)
(declare-fun Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f (Term Term) Term)
; Equation for PulseCore.KnotInstantiation.age_to_
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(125,4-125,11); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (PulseCore.KnotInstantiation.age_to_ @x0 @x1)
     (PulseCore.KnotInstantiation.pack @x1 (PulseCore.KnotInstantiation.unpack @x0)))
    :pattern ((PulseCore.KnotInstantiation.age_to_ @x0 @x1))
    :qid equation_PulseCore.KnotInstantiation.age_to_))
  :named equation_PulseCore.KnotInstantiation.age_to_))
; haseq for Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(99,4-99,145); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ (U_succ U_zero))))
       (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)))
     (Valid
      (Prims.hasEq (U_succ (U_succ (U_succ (U_succ U_zero)))) PulseCore.KnotInstantiation.premem)))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ (U_succ U_zero))))
        (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1))))
    :qid haseqTm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
  :named haseqTm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
; Lemma: PulseCore.KnotInstantiation.approx_read
;;; Fact-ids: Name PulseCore.KnotInstantiation.approx_read; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 PulseCore.KnotInstantiation.address))
     ;; def=PulseCore.KnotInstantiation.fsti(95,10-95,67); use=PulseCore.KnotInstantiation.fst(121,4-121,15)
     (=
      (PulseCore.KnotInstantiation.map_hogs_val
       PulseCore.KnotInstantiation.mem_pred
       PulseCore.KnotInstantiation.mem_pred
       (PulseCore.KnotInstantiation.approx
        (FStar.Ghost.hide U_zero Prims.nat (PulseCore.KnotInstantiation.level_ @x0)))
       (PulseCore.KnotInstantiation.read @x0 @x1))
      (PulseCore.KnotInstantiation.read @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.read @x0 @x1))
    :qid lemma_PulseCore.KnotInstantiation.approx_read))
  :named lemma_PulseCore.KnotInstantiation.approx_read))
; Lemma: PulseCore.KnotInstantiation.read_pack
;;; Fact-ids: Name PulseCore.KnotInstantiation.read_pack; Namespace PulseCore.KnotInstantiation
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.Ghost.erased U_zero Prims.nat))
      (HasType @x1 PulseCore.KnotInstantiation.premem2)
      (HasType @x2 PulseCore.KnotInstantiation.address))
     ;; def=PulseCore.KnotInstantiation.fsti(74,10-74,67); use=PulseCore.KnotInstantiation.fst(91,4-91,13)
     (=
      (PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.pack @x0 @x1) @x2)
      (PulseCore.KnotInstantiation.map_hogs_val
       PulseCore.KnotInstantiation.mem_pred
       PulseCore.KnotInstantiation.mem_pred
       (PulseCore.KnotInstantiation.approx @x0)
       (ApplyTT (ApplyTT PulseCore.KnotInstantiation.__proj__Mkpremem2__item__hogs@tok @x1) @x2))))
    :pattern ((PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.pack @x0 @x1) @x2))
    :qid lemma_PulseCore.KnotInstantiation.read_pack))
  :named lemma_PulseCore.KnotInstantiation.read_pack))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(99,4-99,145); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 PulseCore.KnotInstantiation.premem)
      ;; def=PulseCore.KnotInstantiation.fsti(99,15-99,39); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
      (= (PulseCore.KnotInstantiation.credits_ @x1) (PulseCore.KnotInstantiation.credits_ @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(99,43-99,75); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
      (=
       (PulseCore.KnotInstantiation.current_loc_ @x1)
       (PulseCore.KnotInstantiation.current_loc_ @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(99,79-99,119); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
      (=
       (PulseCore.KnotInstantiation.timeless_heap_of @x1)
       (PulseCore.KnotInstantiation.timeless_heap_of @x2))
      ;; def=PulseCore.KnotInstantiation.fsti(99,123-99,143); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
      (= (PulseCore.KnotInstantiation.level_ @x1) (FStar.Ghost.reveal U_zero Prims.nat @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
  :named refinement_interpretation_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
; refinement kinding
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fsti(99,4-99,145); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid refinement_kinding_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
  :named refinement_kinding_Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f))
; free var typing
;;; Fact-ids: Name PulseCore.KnotInstantiation.age_to_; Namespace PulseCore.KnotInstantiation
(assert
 (! ;; def=PulseCore.KnotInstantiation.fst(125,4-125,11); use=PulseCore.KnotInstantiation.fst(125,4-125,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 PulseCore.KnotInstantiation.premem)
      (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat)))
     (HasType
      (PulseCore.KnotInstantiation.age_to_ @x0 @x1)
      (Tm_refine_ebd2ddbc11eaf26155605ca04ae4611f @x0 @x1)))
    :pattern ((PulseCore.KnotInstantiation.age_to_ @x0 @x1))
    :qid typing_PulseCore.KnotInstantiation.age_to_))
  :named typing_PulseCore.KnotInstantiation.age_to_))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: PulseCore.KnotInstantiation.premem)
;   (n: FStar.Ghost.erased Prims.nat)
;   (a: PulseCore.KnotInstantiation.address).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.age_to_ m n) a ==
;         PulseCore.KnotInstantiation.map_hogs_val (PulseCore.KnotInstantiation.approx n)
;           (PulseCore.KnotInstantiation.read m a) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let read_age_to_’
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
       (HasType @x0 PulseCore.KnotInstantiation.premem)
       (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat))
       (HasType @x2 PulseCore.KnotInstantiation.address))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(132,2-132,4)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fst(130,10-130,72); use=PulseCore.KnotInstantiation.fst(132,2-132,4)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fst(130,10-130,72); use=PulseCore.KnotInstantiation.fst(132,2-132,4)
               (=
                (PulseCore.KnotInstantiation.read (PulseCore.KnotInstantiation.age_to_ @x0 @x1) @x2)
                (PulseCore.KnotInstantiation.map_hogs_val
                 PulseCore.KnotInstantiation.mem_pred
                 PulseCore.KnotInstantiation.mem_pred
                 (PulseCore.KnotInstantiation.approx @x1)
                 (PulseCore.KnotInstantiation.read @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(132,2-132,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(132,2-132,4)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(132,2-132,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(132,2-132,4)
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

; QUERY ID: (PulseCore.KnotInstantiation.read_age_to_, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: PulseCore.KnotInstantiation.premem) (n: FStar.Ghost.erased Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.age_to_ m n) == n ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let level_age_to_’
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
       (HasType @x0 PulseCore.KnotInstantiation.premem)
       (HasType @x1 (FStar.Ghost.erased U_zero Prims.nat)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.KnotInstantiation.fst(136,2-136,4)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.KnotInstantiation.fst(135,10-135,44); use=PulseCore.KnotInstantiation.fst(136,2-136,4)
              (or
               label_2
               ;; def=PulseCore.KnotInstantiation.fst(135,10-135,44); use=PulseCore.KnotInstantiation.fst(136,2-136,4)
               (=
                (PulseCore.KnotInstantiation.level_ (PulseCore.KnotInstantiation.age_to_ @x0 @x1))
                (FStar.Ghost.reveal U_zero Prims.nat @x1))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(136,2-136,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(136,2-136,4)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(136,2-136,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.KnotInstantiation.fst(136,2-136,4)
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

; QUERY ID: (PulseCore.KnotInstantiation.level_age_to_, 1)
; STATUS: unsat
