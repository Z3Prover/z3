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

(declare-fun FStar.Functions.image_of (Universe Universe Term Term Term) Term)
(declare-fun FStar.Functions.in_image (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Injection.Mkinjection (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@0 (Term) Universe)
; Projector
(declare-fun FStar.Injection.Mkinjection_@1 (Term) Universe)
; Projector
(declare-fun FStar.Injection.Mkinjection_@a (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@b (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@f (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkinjection_@is_inj (Term) Term)
(declare-fun FStar.Injection.__proj__Mkinjection__item__f (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.__proj__Mkinjection__item__f@tok (Universe Universe) Term)
(declare-fun FStar.Injection.image_of (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Injection.injection (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Injection.injection@tok (Universe Universe) Term)
(declare-fun FStar.Injection.inverse (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.inverse_f (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Injection.inverse_f@tok (Universe Universe) Term)
(declare-fun FStar.Injection.op_At_Tilde_Greater (Universe Universe Term Term) Term)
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
(declare-fun FStar.Tactics.Easy.easy (Universe Term Term) Term)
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
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_96e32a90a3ce038e9e0436a6c2257362 (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_af83fd8c0c532815cc63e866f4d20b8e (Term Universe Universe Term Term Term) Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; x: a -> y: a -> _: squash (f x == f y) -> squash (x == y)
(declare-fun Tm_arrow_794eb4df83a869b728182ef72e68a48f (Term Universe Term Universe) Term)
; x: image_of i -> y: image_of i -> _: squash (inverse_f i x == inverse_f i y) -> squash (x == y)
(declare-fun Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 (Universe Universe Term Term Term) Term)
; projectee: injection a b -> Prims.GTot (_: a -> Prims.GTot b)
(declare-fun Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 (Universe Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
; i: a @~> b -> y: image_of i -> Prims.GTot a
(declare-fun Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe (Universe Universe) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_4c7cb397ca5023c3d2a577b85a263348 (Universe Universe Term Term) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
(declare-fun Tm_refine_5ae787da0a1953691b89797af030520c (Universe Term Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun
 Tm_refine_e3cf51c9a96739ff8fc85c225f71235c
 (Universe Universe Term Term Term Term Term)
 Term)
; Discriminator definition
(define-fun is-FStar.Injection.Mkinjection ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 157)
  (=
   __@x0
   (FStar.Injection.Mkinjection
    (FStar.Injection.Mkinjection_@0 __@x0)
    (FStar.Injection.Mkinjection_@1 __@x0)
    (FStar.Injection.Mkinjection_@a __@x0)
    (FStar.Injection.Mkinjection_@b __@x0)
    (FStar.Injection.Mkinjection_@f __@x0)
    (FStar.Injection.Mkinjection_@is_inj __@x0)))))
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
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.op_Bar_Tilde_Greater; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_0a554f08efa01f0f1a40539c79900bcb))
  :named @kick_partial_app_0a554f08efa01f0f1a40539c79900bcb))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inverse_lem; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_250ff8b12b68d08c001d7a5256935a55))
  :named @kick_partial_app_250ff8b12b68d08c001d7a5256935a55))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4) @x5))
    :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_288a1915ca99e97a1c5e9caf5aff6712))
  :named @kick_partial_app_288a1915ca99e97a1c5e9caf5aff6712))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_2be080d61ba8abe13f569ece20fb43f0))
  :named @kick_partial_app_2be080d61ba8abe13f569ece20fb43f0))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.lem_pat; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_473cd4268b7717b8de6c661d4c97a314))
  :named @kick_partial_app_473cd4268b7717b8de6c661d4c97a314))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_6d0cde2274085497ab5a865c472f8de0))
  :named @kick_partial_app_6d0cde2274085497ab5a865c472f8de0))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_prod; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_6dd5453c0d564c58a0aa3a7d94531717))
  :named @kick_partial_app_6dd5453c0d564c58a0aa3a7d94531717))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__is_inj; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_882f87c422db74e8854a68acc1c7c225))
  :named @kick_partial_app_882f87c422db74e8854a68acc1c7c225))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.lem_pat; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_98b61d6aa25f74a8b5c86eed6bdd97a1))
  :named @kick_partial_app_98b61d6aa25f74a8b5c86eed6bdd97a1))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_prod; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_a8e4fa7a2faf07cfd24360f2bb885bd4))
  :named @kick_partial_app_a8e4fa7a2faf07cfd24360f2bb885bd4))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_d0687efee645e80ed0adc9c18da6c331))
  :named @kick_partial_app_d0687efee645e80ed0adc9c18da6c331))
; kick_partial_app
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_fe7da4320b496a601f930866fdaa8e99))
  :named @kick_partial_app_fe7da4320b496a601f930866fdaa8e99))
; interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x1 @u2 @x3 @u4))
     (and
      ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 @x1)
          (HasType @x7 (Tm_refine_5ae787da0a1953691b89797af030520c @u2 @x3 @x5 @x6)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_5aa920a17995d0f61a4f940906701385 @u4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f.2))
      ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x1 @u2 @x3 @u4)))
    :qid FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
  :named FStar.Injection_interpretation_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
; interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
      (forall ((@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
          (HasType @x7 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
          (HasType @x8 (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8)
          (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u1 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x6) @x7) @x8))
        :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
         (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6.2))
      ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5))
          (HasType @x7 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u1 @u2 @x3 @x4 @x5)))
    :qid FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
  :named FStar.Injection_interpretation_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
; interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u1 @u2))
     (and
      ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Injection.injection @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1.2))
      ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u1 @u2)))
    :qid FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
  :named FStar.Injection_interpretation_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
; interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fst(3,4-3,13)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u1 @u2))
     (and
      ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fst(3,4-3,13)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Injection.op_At_Tilde_Greater @u1 @u2 @x3 @x4))
          (HasType @x6 (FStar.Injection.image_of @u1 @u2 @x3 @x4 @x5)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fst(3,4-3,13)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe.2))
      ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fst(3,4-3,13)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe.3))))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u1 @u2)))
    :qid FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
  :named FStar.Injection_interpretation_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.List.Tot.Base.map_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4))
     ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
     (forall ((@x5 Term))
      (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
       :pattern ((ApplyTT @x0 @x5))
       :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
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
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 157 (Term_constr_id (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Injection.Mkinjection))
  :named constructor_distinct_FStar.Injection.Mkinjection))
; Constructor distinct
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 144 (Term_constr_id (FStar.Injection.injection @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Injection.injection @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Injection.injection))
  :named constructor_distinct_FStar.Injection.injection))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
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
      (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.injection @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x7 @x8 @u1 @u2))
      (HasTypeFuel @u0 @x6 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x7 @u2 @x5 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.injection @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Injection.Mkinjection))
  :named data_elim_FStar.Injection.Mkinjection))
; data constructor typing intro
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u1 @u2))
      (HasTypeFuel @u0 @x6 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x3 @u2 @x5 @u1)))
     (HasTypeFuel
      @u0
      (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.injection @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.injection @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Injection.Mkinjection@tok))
  :named data_typing_intro_FStar.Injection.Mkinjection@tok))
; Equation for FStar.Functions.in_image
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5)
     (Prims.l_Exists @u0 @x2 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.Functions.in_image))
  :named defn_equation_FStar.Functions.in_image))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Functions.image_of
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(20,4-20,12); use=FStar.Functions.fsti(20,4-20,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4)
     (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.image_of))
  :named equation_FStar.Functions.image_of))
; Equation for FStar.Functions.in_image
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=FStar.Functions.fsti(18,2-18,24); use=FStar.Functions.fsti(18,2-18,24)
     (exists ((@x6 Term))
      (! (and
        (HasType @x6 @x2)
        ;; def=FStar.Functions.fsti(18,16-18,24); use=FStar.Functions.fsti(18,16-18,24)
        (= (ApplyTT @x4 @x6) @x5))
       :qid equation_FStar.Functions.in_image.1)))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Functions.in_image))
  :named equation_FStar.Functions.in_image))
; Equation for FStar.Injection.image_of
;;; Fact-ids: Name FStar.Injection.image_of; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(38,4-38,12); use=FStar.Injection.fsti(38,4-38,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)
     (FStar.Functions.image_of
      @u0
      @u1
      @x2
      @x3
      (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Injection.image_of))
  :named equation_FStar.Injection.image_of))
; Equation for FStar.Injection.inverse
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(47,4-47,11); use=FStar.Injection.fsti(47,4-47,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4)
     (FStar.Injection.Mkinjection
      @u1
      @u0
      (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)
      @x2
      (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4)
      (FStar.Tactics.Easy.easy
       @u1
       (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4)
       (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Injection.inverse))
  :named equation_FStar.Injection.inverse))
; Equation for FStar.Injection.inverse_f
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fst(3,4-3,13); use=FStar.Injection.fst(3,4-3,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5)
     (FStar.IndefiniteDescription.indefinite_description_ghost
      @u0
      @x2
      (Tm_abs_af83fd8c0c532815cc63e866f4d20b8e @x2 @u0 @u1 @x3 @x4 @x5)))
    :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.Injection.inverse_f))
  :named equation_FStar.Injection.inverse_f))
; Equation for FStar.Injection.op_At_Tilde_Greater
;;; Fact-ids: Name FStar.Injection.op_At_Tilde_Greater; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(26,6-26,9); use=FStar.Injection.fsti(26,6-26,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)
     (FStar.Injection.injection @u0 @u1 @x2 @x3))
    :pattern ((FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
    :qid equation_FStar.Injection.op_At_Tilde_Greater))
  :named equation_FStar.Injection.op_At_Tilde_Greater))
; Equation for FStar.Tactics.Easy.easy
;;; Fact-ids: Name FStar.Tactics.Easy.easy; Namespace FStar.Tactics.Easy
(assert
 (! ;; def=FStar.Tactics.Easy.fsti(27,4-27,8); use=FStar.Tactics.Easy.fsti(27,4-27,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.Easy.easy @u0 @x1 @x2) @x2)
    :pattern ((FStar.Tactics.Easy.easy @u0 @x1 @x2))
    :qid equation_FStar.Tactics.Easy.easy))
  :named equation_FStar.Tactics.Easy.easy))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 145 (Term_constr_id (FStar.Injection.injection@tok @u0 @u1)))
    :pattern ((FStar.Injection.injection@tok @u0 @u1))
    :qid fresh_token_FStar.Injection.injection@tok))
  :named fresh_token_FStar.Injection.injection@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Injection.injection @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Injection.Mkinjection @x1)
      (= @u2 (FStar.Injection.Mkinjection_@0 @x1))
      (= @u3 (FStar.Injection.Mkinjection_@1 @x1))
      (= @x4 (FStar.Injection.Mkinjection_@a @x1))
      (= @x5 (FStar.Injection.Mkinjection_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Injection.injection @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Injection.injection))
  :named fuel_guarded_inversion_FStar.Injection.injection))
; function token typing
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1)
     (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u0 @u1))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1))
    :qid function_token_typing_FStar.Injection.__proj__Mkinjection__item__f))
  :named function_token_typing_FStar.Injection.__proj__Mkinjection__item__f))
; function token typing
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fst(3,4-3,13); use=FStar.Injection.fst(3,4-3,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Injection.inverse_f@tok @u0 @u1)
     (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u0 @u1))
    :pattern ((FStar.Injection.inverse_f@tok @u0 @u1))
    :qid function_token_typing_FStar.Injection.inverse_f))
  :named function_token_typing_FStar.Injection.inverse_f))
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
; haseq for Tm_refine_4c7cb397ca5023c3d2a577b85a263348
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named haseqTm_refine_4c7cb397ca5023c3d2a577b85a263348))
; haseq for Tm_refine_5aa920a17995d0f61a4f940906701385
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2))))
    :qid haseqTm_refine_5aa920a17995d0f61a4f940906701385))
  :named haseqTm_refine_5aa920a17995d0f61a4f940906701385))
; haseq for Tm_refine_5ae787da0a1953691b89797af030520c
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5ae787da0a1953691b89797af030520c))
  :named haseqTm_refine_5ae787da0a1953691b89797af030520c))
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
; haseq for Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named haseqTm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_e3cf51c9a96739ff8fc85c225f71235c
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_e3cf51c9a96739ff8fc85c225f71235c))
  :named haseqTm_refine_e3cf51c9a96739ff8fc85c225f71235c))
; interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x0) @x6))
    :pattern ((ApplyTT (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
  :named interpretation_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
; interpretation_Tm_abs_96e32a90a3ce038e9e0436a6c2257362
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u3 @u4 @x5 @x6 @x7) @x0) @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u3 @u4 @x5 @x6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
  :named interpretation_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
; interpretation_Tm_abs_af83fd8c0c532815cc63e866f4d20b8e
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fst(5,18-5,28); use=FStar.Injection.fst(5,18-5,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_af83fd8c0c532815cc63e866f4d20b8e @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.eq2
      @u3
      @x4
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u3) @x1) @x4)
        @x5)
       @x0)
      @x6))
    :pattern ((ApplyTT (Tm_abs_af83fd8c0c532815cc63e866f4d20b8e @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_af83fd8c0c532815cc63e866f4d20b8e))
  :named interpretation_Tm_abs_af83fd8c0c532815cc63e866f4d20b8e))
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! (and
   ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Injection.injection@tok @u0 @u1))
     :pattern ((FStar.Injection.injection@tok @u0 @u1))
     :qid kinding_FStar.Injection.injection@tok))
   ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2))
     :qid kinding_FStar.Injection.injection@tok.1))
   ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Injection.injection @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Injection.injection @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Injection.injection@tok.2)))
  :named kinding_FStar.Injection.injection@tok))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x0 @u1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x0 @u1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
  :named kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
; kinding_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-47,54); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
  :named kinding_Tm_arrow_8f8ef856760de4e888ae3b6029b845c6))
; kinding_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,26); use=FStar.Injection.fsti(18,5-18,26)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
  :named kinding_Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd
;;; Fact-ids: Name FStar.List.Tot.Base.map_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(208,14-208,18); use=FStar.List.Tot.Base.fst(208,22-208,33)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
  :named kinding_Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd))
; kinding_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(40,16-40,58); use=FStar.Injection.fst(3,4-3,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
  :named kinding_Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Exists @u0 @x1 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u0 @u2 @x3 @x4 @x5)))
     ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
     (exists ((@x6 Term))
      (! (and
        (HasType @x6 @x1)
        ;; def=FStar.Functions.fsti(12,30-12,38); use=FStar.Functions.fsti(12,30-12,38)
        (= (ApplyTT @x4 @x6) @x5))
       :qid l_quant_interp_51057bc8427b60b7b8a0cad60466d275.1)))
    :pattern
     ((Valid
       (Prims.l_Exists @u0 @x1 (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x1 @u0 @u2 @x3 @x4 @x5))))
    :qid l_quant_interp_51057bc8427b60b7b8a0cad60466d275))
  :named l_quant_interp_51057bc8427b60b7b8a0cad60466d275))
; Lemma: FStar.Injection.inverse_lem
;;; Fact-ids: Name FStar.Injection.inverse_lem; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
      (HasType @x5 (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)))
     ;; def=FStar.Injection.fsti(43,19-43,43); use=FStar.Injection.fst(7,4-7,15)
     (=
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
      @x5))
    :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.Injection.inverse_lem))
  :named lemma_FStar.Injection.inverse_lem))
; Lemma: FStar.Injection.lem_pat
;;; Fact-ids: Name FStar.Injection.lem_pat; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
      (HasType @x5 @x2))
     ;; def=FStar.Injection.fsti(54,10-54,38); use=FStar.Injection.fsti(54,10-54,38)
     (=
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.Injection.__proj__Mkinjection__item__f@tok @u1 @u0)
          (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4))
         @x2)
        (FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
         @x4)
        @x5))
      @x5))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
        @x4)
       @x5))
    :qid lemma_FStar.Injection.lem_pat))
  :named lemma_FStar.Injection.lem_pat))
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
; Projector equation
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (FStar.Injection.Mkinjection_@f @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Injection.Mkinjection_@f))
  :named proj_equation_FStar.Injection.Mkinjection_@f))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@0 (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@0))
  :named projection_inverse_FStar.Injection.Mkinjection_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@1 (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@1))
  :named projection_inverse_FStar.Injection.Mkinjection_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@a (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@a))
  :named projection_inverse_FStar.Injection.Mkinjection_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@b (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@b))
  :named projection_inverse_FStar.Injection.Mkinjection_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkinjection_@f (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@f))
  :named projection_inverse_FStar.Injection.Mkinjection_@f))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Injection.Mkinjection_@is_inj (FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Injection.Mkinjection @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkinjection_@is_inj))
  :named projection_inverse_FStar.Injection.Mkinjection_@is_inj))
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
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
      (= @x4 @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named refinement_interpretation_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
      (= @x3 @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa920a17995d0f61a4f940906701385 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_interpretation_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5ae787da0a1953691b89797af030520c @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
      (= (ApplyTT @x3 @x4) (ApplyTT @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5ae787da0a1953691b89797af030520c @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5ae787da0a1953691b89797af030520c))
  :named refinement_interpretation_Tm_refine_5ae787da0a1953691b89797af030520c))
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
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fsti(21,6-21,18)
      (Valid
       ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Functions.fsti(21,6-21,18)
       (FStar.Functions.in_image @u2 @u3 @x4 @x5 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named refinement_interpretation_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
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
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
      (=
       (FStar.Injection.inverse_f @u2 @u3 @x4 @x5 @x6 @x7)
       (FStar.Injection.inverse_f @u2 @u3 @x4 @x5 @x6 @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
  :named refinement_interpretation_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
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
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named refinement_kinding_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.coerce_eq; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(645,44-645,52); use=FStar.Pervasives.fsti(645,44-645,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa920a17995d0f61a4f940906701385 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
  :named refinement_kinding_Tm_refine_5aa920a17995d0f61a4f940906701385))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(21,25-21,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5ae787da0a1953691b89797af030520c @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5ae787da0a1953691b89797af030520c))
  :named refinement_kinding_Tm_refine_5ae787da0a1953691b89797af030520c))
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
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(21,2-21,19); use=FStar.Functions.fsti(21,2-21,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
  :named refinement_kinding_Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(48,2-50,16)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
  :named refinement_kinding_Tm_refine_e3cf51c9a96739ff8fc85c225f71235c))
; subterm ordering
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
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
      (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.injection @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Injection.Mkinjection @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.injection @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Injection.Mkinjection))
  :named subterm_ordering_FStar.Injection.Mkinjection))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Injection.__proj__Mkinjection__item__f.1))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1))
    :qid token_correspondence_FStar.Injection.__proj__Mkinjection__item__f))
  :named token_correspondence_FStar.Injection.__proj__Mkinjection__item__f))
; name-token correspondence
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,5-18,14); use=FStar.Injection.fsti(18,5-18,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2) @x3)
     (FStar.Injection.injection @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Injection.injection@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Injection.injection @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Injection.injection@tok))
  :named token_correspondence_FStar.Injection.injection@tok))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fst(3,4-3,13); use=FStar.Injection.fst(3,4-3,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Injection.fst(3,4-3,13); use=FStar.Injection.fst(3,4-3,13)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.inverse_f@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.Injection.inverse_f.1))
    :pattern ((FStar.Injection.inverse_f@tok @u0 @u1))
    :qid token_correspondence_FStar.Injection.inverse_f))
  :named token_correspondence_FStar.Injection.inverse_f))
; free var typing
;;; Fact-ids: Name FStar.Functions.image_of; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(20,4-20,12); use=FStar.Functions.fsti(20,4-20,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :pattern ((FStar.Functions.image_of @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.image_of))
  :named typing_FStar.Functions.image_of))
; free var typing
;;; Fact-ids: Name FStar.Functions.in_image; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(17,4-17,12); use=FStar.Functions.fsti(17,4-17,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1))
      (HasType @x5 @x3))
     (HasType (FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.Functions.in_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Functions.in_image))
  :named typing_FStar.Functions.in_image))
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
;;; Fact-ids: Name FStar.Injection.__proj__Mkinjection__item__f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(19,2-19,3); use=FStar.Injection.fsti(19,2-19,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.injection @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
      (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.__proj__Mkinjection__item__f))
  :named typing_FStar.Injection.__proj__Mkinjection__item__f))
; free var typing
;;; Fact-ids: Name FStar.Injection.image_of; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(38,4-38,12); use=FStar.Injection.fsti(38,4-38,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)))
     (HasType (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :pattern ((FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.image_of))
  :named typing_FStar.Injection.image_of))
; free var typing
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(47,4-47,11); use=FStar.Injection.fsti(47,4-47,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4)
      (FStar.Injection.op_At_Tilde_Greater
       @u1
       @u0
       (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)
       @x2)))
    :pattern ((FStar.Injection.inverse @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.inverse))
  :named typing_FStar.Injection.inverse))
; free var typing
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fst(3,4-3,13); use=FStar.Injection.fst(3,4-3,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
      (HasType @x5 (FStar.Injection.image_of @u0 @u1 @x2 @x3 @x4)))
     (HasType (FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5) @x2))
    :pattern ((FStar.Injection.inverse_f @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Injection.inverse_f))
  :named typing_FStar.Injection.inverse_f))
; free var typing
;;; Fact-ids: Name FStar.Injection.op_At_Tilde_Greater; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(26,6-26,9); use=FStar.Injection.fsti(26,6-26,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3))
    :qid typing_FStar.Injection.op_At_Tilde_Greater))
  :named typing_FStar.Injection.op_At_Tilde_Greater))
; free var typing
;;; Fact-ids: Name FStar.Tactics.Easy.easy; Namespace FStar.Tactics.Easy
(assert
 (! ;; def=FStar.Tactics.Easy.fsti(27,4-27,8); use=FStar.Tactics.Easy.fsti(27,4-27,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Tactics.Easy.easy @u0 @x1 @x2) @x1))
    :pattern ((FStar.Tactics.Easy.easy @u0 @x1 @x2))
    :qid typing_FStar.Tactics.Easy.easy))
  :named typing_FStar.Tactics.Easy.easy))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2
;;; Fact-ids: Name FStar.Functions.is_surj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(12,16-12,38); use=FStar.Functions.fsti(12,16-12,38)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
  :named typing_Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2))
; typing_Tm_abs_96e32a90a3ce038e9e0436a6c2257362
;;; Fact-ids: Name FStar.Injection.inverse; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 @u0 @u1 @x2 @x3 @x4))
    :pattern ((Tm_abs_96e32a90a3ce038e9e0436a6c2257362 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
  :named typing_Tm_abs_96e32a90a3ce038e9e0436a6c2257362))
; typing_Tm_abs_af83fd8c0c532815cc63e866f4d20b8e
;;; Fact-ids: Name FStar.Injection.inverse_f; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fst(5,18-5,28); use=FStar.Injection.fst(5,18-5,28)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_af83fd8c0c532815cc63e866f4d20b8e @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_af83fd8c0c532815cc63e866f4d20b8e @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_af83fd8c0c532815cc63e866f4d20b8e))
  :named typing_Tm_abs_af83fd8c0c532815cc63e866f4d20b8e))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___119 () Universe)
; universe local constant
(declare-fun uu___120 () Universe)
(declare-fun label_1 () Bool)




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u0 @u1) @x2) @x3)
      @x4))
    :pattern ((FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_46edf28d01d4b1802bd293ee1e4df08d))
  :named @kick_partial_app_46edf28d01d4b1802bd293ee1e4df08d))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (f: (_: a -> b))
;   (is_inj: (x: a -> y: a -> _: Prims.squash (f x == f y) -> Prims.squash (x == y))).
;   (* - Could not prove post-condition *)
;   forall (x: a). f x == (FStar.Injection.Mkinjection f is_inj).f x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_cinj’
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
       (HasType @x0 (Tm_type uu___119))
       (HasType @x1 (Tm_type uu___120))
       (HasType @x2 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 uu___119 uu___120))
       (HasType @x3 (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x0 uu___120 @x2 uu___119)))
      ;; def=FStar.Injection.fsti(83,21-83,46); use=FStar.Injection.fsti(106,7-106,8)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x0)
         ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(106,7-106,8)
         (or
          label_1
          ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(106,7-106,8)
          (=
           (ApplyTT @x2 @x4)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___119 uu___120) @x0)
              @x1)
             (FStar.Injection.Mkinjection uu___119 uu___120 @x0 @x1 @x2 @x3))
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

; QUERY ID: (FStar.Injection.mk_cinj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___80 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type).
;   (* - Could not prove post-condition *)
;   forall (x: a) (y: a) (_: Prims.squash (x == y)). (* - Could not prove post-condition *) x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cinj_id’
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
      (HasType @x0 (Tm_type uu___80))
      ;; def=FStar.Injection.fsti(110,30-110,40); use=FStar.Injection.fsti(110,30-110,40)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 @x0)
          (HasType @x2 @x0)
          (HasType @x3 (Tm_refine_5aa920a17995d0f61a4f940906701385 uu___80 @x1 @x2)))
         ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(110,30-110,37)
         (or
          label_1
          ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(110,30-110,37)
          (= @x1 @x2)))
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

; QUERY ID: (FStar.Injection.cinj_id, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.fin (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Inl (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Inr (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.either (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.either@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.uu___is_Inl (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.uu___is_Inr (Universe Universe Term Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_a828023d3a7e4668dd6296b4c3d57fed (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 448)
  (=
   __@x0
   (FStar.Pervasives.Inl
    (FStar.Pervasives.Inl_@0 __@x0)
    (FStar.Pervasives.Inl_@1 __@x0)
    (FStar.Pervasives.Inl_@a __@x0)
    (FStar.Pervasives.Inl_@b __@x0)
    (FStar.Pervasives.Inl_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Inr ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 453)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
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
; Assumption: FStar.Pervasives.either__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.either__uu___haseq; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.either__uu___haseq.1))
    :qid assumption_FStar.Pervasives.either__uu___haseq))
  :named assumption_FStar.Pervasives.either__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 448 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 453 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 441 (Term_constr_id (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.either))
  :named constructor_distinct_FStar.Pervasives.either))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inl))
  :named data_elim_FStar.Pervasives.Inl))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inr))
  :named data_elim_FStar.Pervasives.Inr))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inl@tok))
  :named data_typing_intro_FStar.Pervasives.Inl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inr@tok))
  :named data_typing_intro_FStar.Pervasives.Inr@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inl; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inl @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inl))
  :named disc_equation_FStar.Pervasives.Inl))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inr @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inr))
  :named disc_equation_FStar.Pervasives.Inr))
; Equation for FStar.Fin.fin
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,4-40,7); use=FStar.Fin.fsti(40,4-40,7)
  (forall ((@x0 Term))
   (! (= (FStar.Fin.fin @x0) (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0))
    :pattern ((FStar.Fin.fin @x0))
    :qid equation_FStar.Fin.fin))
  :named equation_FStar.Fin.fin))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 442 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.either@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.either@tok))
  :named fresh_token_FStar.Pervasives.either@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Pervasives.Inl @x1)
       (= @u2 (FStar.Pervasives.Inl_@0 @x1))
       (= @u3 (FStar.Pervasives.Inl_@1 @x1))
       (= @x4 (FStar.Pervasives.Inl_@a @x1))
       (= @x5 (FStar.Pervasives.Inl_@b @x1)))
      (and
       (is-FStar.Pervasives.Inr @x1)
       (= @u2 (FStar.Pervasives.Inr_@0 @x1))
       (= @u3 (FStar.Pervasives.Inr_@1 @x1))
       (= @x4 (FStar.Pervasives.Inr_@a @x1))
       (= @x5 (FStar.Pervasives.Inr_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.either))
  :named fuel_guarded_inversion_FStar.Pervasives.either))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_a828023d3a7e4668dd6296b4c3d57fed
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0))))
    :qid haseqTm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named haseqTm_refine_a828023d3a7e4668dd6296b4c3d57fed))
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
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (and
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.either@tok @u0 @u1))
     :pattern ((FStar.Pervasives.either@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.either@tok))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.either@tok.1))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.either @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.either@tok.2)))
  :named kinding_FStar.Pervasives.either@tok))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@0 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@0))
  :named projection_inverse_FStar.Pervasives.Inl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@1 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@1))
  :named projection_inverse_FStar.Pervasives.Inl_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@a (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@a))
  :named projection_inverse_FStar.Pervasives.Inl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@b (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@b))
  :named projection_inverse_FStar.Pervasives.Inl_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@v (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@v))
  :named projection_inverse_FStar.Pervasives.Inl_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@0 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@0))
  :named projection_inverse_FStar.Pervasives.Inr_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@1 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@1))
  :named projection_inverse_FStar.Pervasives.Inr_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@a (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@a))
  :named projection_inverse_FStar.Pervasives.Inr_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@b (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@b))
  :named projection_inverse_FStar.Pervasives.Inr_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@v (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@v))
  :named projection_inverse_FStar.Pervasives.Inr_@v))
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
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Fin.fsti(40,27-40,33)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Fin.fsti(40,37-40,42)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x2)))
    :qid refinement_interpretation_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named refinement_interpretation_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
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
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,19-40,43); use=FStar.Fin.fsti(40,19-40,43)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a828023d3a7e4668dd6296b4c3d57fed @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
  :named refinement_kinding_Tm_refine_a828023d3a7e4668dd6296b4c3d57fed))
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
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inl))
  :named subterm_ordering_FStar.Pervasives.Inl))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inr))
  :named subterm_ordering_FStar.Pervasives.Inr))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.either@tok))
  :named token_correspondence_FStar.Pervasives.either@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Fin.fin; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(40,4-40,7); use=FStar.Fin.fsti(40,4-40,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.Fin.fin @x0) (Tm_type U_zero)))
    :pattern ((FStar.Fin.fin @x0))
    :qid typing_FStar.Fin.fin))
  :named typing_FStar.Fin.fin))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inl; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.uu___is_Inl))
  :named typing_FStar.Pervasives.uu___is_Inl))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.uu___is_Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.uu___is_Inr))
  :named typing_FStar.Pervasives.uu___is_Inr))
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
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (_: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2)).
;     (* - Could not prove post-condition *)
;     forall (k: Prims.pure_post (FStar.Fin.fin (n1 + n2))).
;       (forall (x: FStar.Fin.fin (n1 + n2)). {:pattern Prims.guard_free (k x)} k x) ==>
;       (~(Inl? _) /\ ~(Inr? _) ==> Prims.l_False) /\
;       (forall (b: FStar.Fin.fin n1).
;           _ == FStar.Pervasives.Inl b ==> 0 <= b /\ b < n1 ==> 0 <= b /\ b < n1 + n2) /\
;       (~(Inl? _) ==>
;         (forall (b: FStar.Fin.fin n2).
;             _ == FStar.Pervasives.Inr b ==> 0 <= n1 + b /\ n1 + b < n1 + n2))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_nat_sum_f’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
         ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.pure_post U_zero (FStar.Fin.fin (Prims.op_Addition @x0 @x1))))
             ;; def=Prims.fst(368,29-368,90); use=FStar.Injection.fsti(116,2-118,21)
             (forall ((@x4 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(116,2-118,21)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(116,2-118,21)
                (ApplyTT @x3 @x4))
               :pattern ((ApplyTT @x3 @x4))
               :qid @query.3)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fsti(116,2-118,21)
            (and
             (implies
              ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
              (and
               ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
               (not
                ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
                (BoxBool_proj_0
                 (FStar.Pervasives.uu___is_Inl
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  @x2)))
               ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
               (not
                ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
                (BoxBool_proj_0
                 (FStar.Pervasives.uu___is_Inr
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)
                  @x2))))
              label_1)
             ;; def=Prims.fst(381,28-381,49); use=FStar.Injection.fsti(116,2-118,21)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.Fin.fin @x0))
                 ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
                 (=
                  @x2
                  (FStar.Pervasives.Inl U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1) @x4))
                 ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Injection.fsti(117,15-117,16)
                 (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x4))
                 ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Injection.fsti(117,15-117,16)
                 (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x0)))
                ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Injection.fsti(117,15-117,16)
                (and
                 ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Injection.fsti(117,15-117,16)
                 (or
                  label_2
                  ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Injection.fsti(117,15-117,16)
                  (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x4)))
                 ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Injection.fsti(117,15-117,16)
                 (or
                  label_3
                  ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Injection.fsti(117,15-117,16)
                  (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (Prims.op_Addition @x0 @x1))))))
               :qid @query.4))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Injection.fsti(116,2-118,21)
              (not
               ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
               (BoxBool_proj_0
                (FStar.Pervasives.uu___is_Inl
                 U_zero
                 U_zero
                 (FStar.Fin.fin @x0)
                 (FStar.Fin.fin @x1)
                 @x2)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Injection.fsti(116,2-118,21)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 (FStar.Fin.fin @x1))
                  ;; def=FStar.Injection.fsti(116,2-118,21); use=FStar.Injection.fsti(116,2-118,21)
                  (=
                   @x2
                   (FStar.Pervasives.Inr U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1) @x4)))
                 ;; def=FStar.Fin.fsti(40,27-40,42); use=FStar.Injection.fsti(118,15-118,21)
                 (and
                  ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Injection.fsti(118,15-118,21)
                  (or
                   label_4
                   ;; def=FStar.Fin.fsti(40,27-40,33); use=FStar.Injection.fsti(118,15-118,21)
                   (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (Prims.op_Addition @x0 @x4))))
                  ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Injection.fsti(118,15-118,21)
                  (or
                   label_5
                   ;; def=FStar.Fin.fsti(40,37-40,42); use=FStar.Injection.fsti(118,15-118,21)
                   (<
                    (BoxInt_proj_0 (Prims.op_Addition @x0 @x4))
                    (BoxInt_proj_0 (Prims.op_Addition @x0 @x1))))))
                :qid @query.5)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Injection.inj_nat_sum_f, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_71785abbe24df02562cc85d77679ea03 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(122,2-122,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_71785abbe24df02562cc85d77679ea03 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_71785abbe24df02562cc85d77679ea03 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_71785abbe24df02562cc85d77679ea03))
  :named refinement_kinding_Tm_refine_71785abbe24df02562cc85d77679ea03))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(122,2-122,31)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_71785abbe24df02562cc85d77679ea03 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(122,2-122,31)
      (=
       (let ((@lb5 @x3))
        (ite
         (is-FStar.Pervasives.Inl @lb5)
         (FStar.Pervasives.Inl_@v @lb5)
         (ite
          (is-FStar.Pervasives.Inr @lb5)
          (Prims.op_Addition @x2 (FStar.Pervasives.Inr_@v @lb5))
          Tm_unit)))
       (let ((@lb5 @x4))
        (ite
         (is-FStar.Pervasives.Inl @lb5)
         (FStar.Pervasives.Inl_@v @lb5)
         (ite
          (is-FStar.Pervasives.Inr @lb5)
          (Prims.op_Addition @x2 (FStar.Pervasives.Inr_@v @lb5))
          Tm_unit))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_71785abbe24df02562cc85d77679ea03 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_71785abbe24df02562cc85d77679ea03))
  :named refinement_interpretation_Tm_refine_71785abbe24df02562cc85d77679ea03))
; haseq for Tm_refine_71785abbe24df02562cc85d77679ea03
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(122,2-122,31)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_71785abbe24df02562cc85d77679ea03 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_71785abbe24df02562cc85d77679ea03 @x0 @x1 @x2))))
    :qid haseqTm_refine_71785abbe24df02562cc85d77679ea03))
  :named haseqTm_refine_71785abbe24df02562cc85d77679ea03))
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (x: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2))
;     (y: FStar.Pervasives.either (FStar.Fin.fin n1) (FStar.Fin.fin n2))
;     (_:
;     Prims.squash ((match x with
;           | FStar.Pervasives.Inl i -> i
;           | FStar.Pervasives.Inr j -> n1 + j) ==
;         (match y with
;           | FStar.Pervasives.Inl i -> i
;           | FStar.Pervasives.Inr j -> n1 + j))).
;     (* - Could not prove post-condition *) x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cinj_nat_sum’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=FStar.Injection.fsti(122,2-122,31); use=FStar.Injection.fsti(122,2-122,31)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType
           @x2
           (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
          (HasType
           @x3
           (FStar.Pervasives.either U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1)))
          (HasType @x4 (Tm_refine_71785abbe24df02562cc85d77679ea03 @x0 @x2 @x3)))
         ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(122,2-122,9)
         (or
          label_1
          ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(122,2-122,9)
          (= @x2 @x3)))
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

; QUERY ID: (FStar.Injection.cinj_nat_sum, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Functions.is_inj (Universe Universe Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Tm_abs_595f139d091b49f00427621a6c2c3958 (Term Universe Universe Term Term) Term)
(declare-fun Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a (Term Universe Universe Term Term Term) Term)
; Equation for FStar.Functions.is_inj
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4)
     (Prims.l_Forall @u0 @x2 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x2 @u0 @u1 @x3 @x4)))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid defn_equation_FStar.Functions.is_inj))
  :named defn_equation_FStar.Functions.is_inj))
; Equation for FStar.Functions.is_inj
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
     ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 @x2)
         (HasType @x6 @x2)
         ;; def=FStar.Functions.fsti(9,22-9,34); use=FStar.Functions.fsti(9,22-9,34)
         (= (ApplyTT @x4 @x5) (ApplyTT @x4 @x6)))
        ;; def=FStar.Functions.fsti(9,39-9,47); use=FStar.Functions.fsti(9,39-9,47)
        (= @x5 @x6))
       :qid equation_FStar.Functions.is_inj.1)))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Functions.is_inj))
  :named equation_FStar.Functions.is_inj))
; interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u2 @u3 @x4 @x5) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u2 @u3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958))
  :named interpretation_Tm_abs_595f139d091b49f00427621a6c2c3958))
; interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.eq2 @u3 @x4 (ApplyTT @x5 @x6) (ApplyTT @x5 @x0))
      (Prims.eq2 @u2 @x1 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x1 @u2 @u3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
  :named interpretation_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u0 @u2 @x3 @x4)))
     ;; def=FStar.Functions.fsti(9,2-9,47); use=FStar.Functions.fsti(9,2-9,47)
     (forall ((@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x5 @x1)
         (HasType @x6 @x1)
         ;; def=FStar.Functions.fsti(9,22-9,34); use=FStar.Functions.fsti(9,22-9,34)
         (= (ApplyTT @x4 @x5) (ApplyTT @x4 @x6)))
        ;; def=FStar.Functions.fsti(9,39-9,47); use=FStar.Functions.fsti(9,39-9,47)
        (= @x5 @x6))
       :qid l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_595f139d091b49f00427621a6c2c3958 @x1 @u0 @u2 @x3 @x4))))
    :qid l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8))
  :named l_quant_interp_709c0178ac3b2acecffcf26d8844f4f8))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; free var typing
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(8,4-8,10); use=FStar.Functions.fsti(8,4-8,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x2 @x3 @u0 @u1)))
     (HasType (FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Functions.is_inj @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Functions.is_inj))
  :named typing_FStar.Functions.is_inj))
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
; typing_Tm_abs_595f139d091b49f00427621a6c2c3958
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_595f139d091b49f00427621a6c2c3958 @x0 @u1 @u2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_595f139d091b49f00427621a6c2c3958 @x0 @u1 @u2 @x3 @x4))
    :qid typing_Tm_abs_595f139d091b49f00427621a6c2c3958))
  :named typing_Tm_abs_595f139d091b49f00427621a6c2c3958))
; typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a
;;; Fact-ids: Name FStar.Functions.is_inj; Namespace FStar.Functions
(assert
 (! ;; def=FStar.Functions.fsti(9,9-9,47); use=FStar.Functions.fsti(9,9-9,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x0 @u1 @u2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a @x0 @u1 @u2 @x3 @x4 @x5))
    :qid typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
  :named typing_Tm_abs_c6adf31bca9bc85541af23e2e8f4a25a))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat) (i: FStar.Fin.fin n1 @~> FStar.Fin.fin n2).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). n1 <= n2 ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (n1 > n2 == true ==>
;           n2 < n1 /\
;           (forall (any_result: Prims.nat).
;               n2 == any_result ==>
;               (forall (pure_result: Prims.unit). ~(FStar.Functions.is_inj i.f) ==> k pure_result))) /\
;         (~(n1 > n2 = true) ==>
;           (forall (b: Prims.bool). n1 > n2 == b ==> (forall (any_result: Prims.unit). k any_result))
;         ))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __inj_cardinal’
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
       (HasType @x1 Prims.nat)
       (HasType
        @x2
        (FStar.Injection.op_At_Tilde_Greater U_zero U_zero (FStar.Fin.fin @x0) (FStar.Fin.fin @x1))))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Injection.fst(15,4-16,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Injection.fst(14,19-14,27); use=FStar.Injection.fst(15,4-16,32)
              (or
               label_2
               ;; def=FStar.Injection.fst(14,19-14,27); use=FStar.Injection.fst(15,4-16,32)
               (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(15,4-16,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(15,4-16,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(15,4-16,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(15,4-16,32)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(368,4-368,99); use=FStar.Injection.fst(15,4-16,32)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Injection.fst(15,4-16,32)
             (forall ((@x5 Term))
              (! (implies
                ;; def=Prims.fst(368,75-368,81); use=FStar.Injection.fst(15,4-16,32)
                (Valid
                 ;; def=Prims.fst(368,75-368,81); use=FStar.Injection.fst(15,4-16,32)
                 (ApplyTT @x3 @x5))
                ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fst(15,4-16,32)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fst(15,4-16,32)
                 (ApplyTT @x4 @x5)))
               :weight 0
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            ;; def=Prims.fst(355,2-355,39); use=FStar.Injection.fst(15,4-16,32)
            (and
             (implies
              ;; def=FStar.Injection.fst(15,7-15,14); use=FStar.Injection.fst(15,7-15,14)
              (= (Prims.op_GreaterThan @x0 @x1) (BoxBool true))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fst(15,4-16,32)
              (and
               ;; def=FStar.Functions.fsti(58,28-58,35); use=FStar.Injection.fst(16,26-16,28)
               (or
                label_3
                ;; def=FStar.Functions.fsti(58,28-58,35); use=FStar.Injection.fst(16,26-16,28)
                (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x0)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fst(15,4-16,32)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.nat)
                   ;; def=FStar.Functions.fsti(58,21-58,23); use=FStar.Injection.fst(15,4-16,32)
                   (= @x1 @x5))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Injection.fst(16,16-16,22)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Functions.fsti(59,10-59,24); use=FStar.Injection.fst(16,16-16,22)
                      (not
                       ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Injection.fst(16,16-16,22)
                       (Valid
                        ;; def=FStar.Functions.fsti(59,13-59,23); use=FStar.Injection.fst(16,16-16,22)
                        (FStar.Functions.is_inj
                         U_zero
                         U_zero
                         (FStar.Fin.fin @x0)
                         (FStar.Fin.fin @x1)
                         (FStar.Injection.__proj__Mkinjection__item__f
                          U_zero
                          U_zero
                          (FStar.Fin.fin @x0)
                          (FStar.Fin.fin @x1)
                          @x2)))))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(16,16-16,22)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(16,16-16,22)
                      (ApplyTT @x4 @x6)))
                    :qid @query.6)))
                 :qid @query.5))))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=FStar.Injection.fst(15,4-16,32)
              (not
               ;; def=FStar.Injection.fst(15,7-15,14); use=FStar.Injection.fst(15,7-15,14)
               (= (Prims.op_GreaterThan @x0 @x1) (BoxBool true)))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Injection.fst(15,4-16,32)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.bool)
                  ;; def=FStar.Injection.fst(15,4-16,32); use=FStar.Injection.fst(15,4-16,32)
                  (= (Prims.op_GreaterThan @x0 @x1) @x5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fst(15,4-16,32)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fst(15,4-16,32)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fst(15,4-16,32)
                     (ApplyTT @x4 @x6)))
                   :qid @query.8)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Injection.__inj_cardinal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (n1: Prims.nat) (n2: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (exists (b: FStar.Fin.fin n1 @~> FStar.Fin.fin n2). Prims.l_True) /\
;     (forall (pure_result: Prims.unit). n1 <= n2 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: FStar.Fin.fin n1 @~> FStar.Fin.fin n2). n1 <= n2) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_cardinal’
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
      (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Injection.fst(19,20-19,56); use=FStar.Injection.fst(21,4-21,49)
          (exists ((@x3 Term))
           (! (HasType
             @x3
             (FStar.Injection.op_At_Tilde_Greater
              U_zero
              U_zero
              (FStar.Fin.fin @x0)
              (FStar.Fin.fin @x1)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Injection.fst(21,4-21,49)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Injection.fst(20,19-20,27); use=FStar.Injection.fst(21,4-21,49)
              (or
               label_2
               ;; def=FStar.Injection.fst(20,19-20,27); use=FStar.Injection.fst(21,4-21,49)
               (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(21,4-21,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(21,4-21,49)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(21,4-21,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(21,4-21,49)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Injection.fst(21,4-21,49)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Injection.fst(21,14-21,26)
             (forall ((@x4 Term))
              (! (implies
                (HasType
                 @x4
                 (FStar.Injection.op_At_Tilde_Greater
                  U_zero
                  U_zero
                  (FStar.Fin.fin @x0)
                  (FStar.Fin.fin @x1)))
                ;; def=FStar.Injection.fst(14,19-14,27); use=FStar.Injection.fst(21,14-21,26)
                (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))
               :qid @query.5)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(21,4-21,49)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(21,4-21,49)
             (ApplyTT @x2 @x3)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Injection.inj_cardinal, 1)
; STATUS: unsat
