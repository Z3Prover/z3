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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_2758add7eca0b67c2d28ccdc0f0d60b2 (Term Universe Universe Term Term Term) Term)
; x: a -> y: a -> _: squash (f x == f y) -> squash (x == y)
(declare-fun Tm_arrow_794eb4df83a869b728182ef72e68a48f (Term Universe Term Universe) Term)
; projectee: injection a b -> Prims.GTot (_: a -> Prims.GTot b)
(declare-fun Tm_arrow_cdcbcd0a708a4f40c7fb1ebb161ab4c1 (Universe Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
(declare-fun Tm_refine_5aa920a17995d0f61a4f940906701385 (Universe Term Term) Term)
(declare-fun Tm_refine_5ae787da0a1953691b89797af030520c (Universe Term Term Term) Term)
(declare-fun Tm_refine_8cbc45db9fda85731d327fb16b4e6ac3 (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
; kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f
;;; Fact-ids: Name FStar.Injection.injection; Namespace FStar.Injection; Name FStar.Injection.Mkinjection; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(18,16-21,45); use=FStar.Injection.fsti(21,13-21,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x0 @u1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_794eb4df83a869b728182ef72e68a48f @x0 @u1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
  :named kinding_Tm_arrow_794eb4df83a869b728182ef72e68a48f))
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
(declare-fun uu___24 () Universe)
; universe local constant
(declare-fun uu___25 () Universe)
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
    :qid @kick_partial_app_94bdf4f1655baa36b6499aa0bb6a2b71))
  :named @kick_partial_app_94bdf4f1655baa36b6499aa0bb6a2b71))
; Encoding query formula : forall (a: Type) (b: Type) (i: a @~> b) (y: FStar.Injection.image_of i).
;   (* - Could not prove post-condition *) exists (x: a). i.f x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inverse_f’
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
       (HasType @x0 (Tm_type uu___24))
       (HasType @x1 (Tm_type uu___25))
       (HasType @x2 (FStar.Injection.op_At_Tilde_Greater uu___24 uu___25 @x0 @x1))
       (HasType @x3 (FStar.Injection.image_of uu___24 uu___25 @x0 @x1 @x2)))
      ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.Injection.fst(5,18-5,28)
      (or
       label_1
       ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=FStar.Injection.fst(5,18-5,28)
       (exists ((@x4 Term))
        (! (and
          (HasType @x4 @x0)
          ;; def=FStar.Injection.fst(5,18-5,28); use=FStar.Injection.fst(5,18-5,28)
          (=
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___24 uu___25) @x0)
              @x1)
             @x2)
            @x4)
           @x3))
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Injection.inverse_f, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
(declare-fun FStar.Injection.inverse_f (Universe Universe Term Term Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Tm_abs_af83fd8c0c532815cc63e866f4d20b8e (Term Universe Universe Term Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___88 () Universe)
; universe local constant
(declare-fun uu___89 () Universe)
(declare-fun label_2 () Bool)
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
    :qid @kick_partial_app_b1c4c0f2728bf0baac2f1327ad76fafe))
  :named @kick_partial_app_b1c4c0f2728bf0baac2f1327ad76fafe))
; Encoding query formula : forall (a: Type) (b: Type) (i: a @~> b) (y: FStar.Injection.image_of i).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). i.f (FStar.Injection.inverse_f i y) == y ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inverse_lem’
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
       (HasType @x0 (Tm_type uu___88))
       (HasType @x1 (Tm_type uu___89))
       (HasType @x2 (FStar.Injection.op_At_Tilde_Greater uu___88 uu___89 @x0 @x1))
       (HasType @x3 (FStar.Injection.image_of uu___88 uu___89 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Injection.fst(10,4-10,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Injection.fst(8,19-8,43); use=FStar.Injection.fst(10,4-10,6)
              (or
               label_2
               ;; def=FStar.Injection.fst(8,19-8,43); use=FStar.Injection.fst(10,4-10,6)
               (=
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___88 uu___89) @x0)
                   @x1)
                  @x2)
                 (FStar.Injection.inverse_f uu___88 uu___89 @x0 @x1 @x2 @x3))
                @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(10,4-10,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(10,4-10,6)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(10,4-10,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fst(10,4-10,6)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.Injection.inverse_lem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
; universe local constant
(declare-fun uu___121 () Universe)
; universe local constant
(declare-fun uu___122 () Universe)
(declare-fun label_1 () Bool)
(declare-fun
 Tm_refine_e3cf51c9a96739ff8fc85c225f71235c
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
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
; refinement_interpretation
;;; Fact-ids: 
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
; haseq for Tm_refine_e3cf51c9a96739ff8fc85c225f71235c
;;; Fact-ids: 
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
; Encoding query formula : forall (a: Type) (b: Type) (i: a @~> b).
;   (* - Could not prove post-condition *)
;   forall (x: FStar.Injection.image_of i)
;     (y: FStar.Injection.image_of i)
;     (_: Prims.squash (FStar.Injection.inverse_f i x == FStar.Injection.inverse_f i y)).
;     (* - Could not prove post-condition *) x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inverse’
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
       (HasType @x0 (Tm_type uu___121))
       (HasType @x1 (Tm_type uu___122))
       (HasType @x2 (FStar.Injection.op_At_Tilde_Greater uu___121 uu___122 @x0 @x1)))
      ;; def=FStar.Injection.fsti(48,2-50,16); use=FStar.Injection.fsti(48,2-50,16)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Injection.image_of uu___121 uu___122 @x0 @x1 @x2))
          (HasType @x4 (FStar.Injection.image_of uu___121 uu___122 @x0 @x1 @x2))
          (HasType
           @x5
           (Tm_refine_e3cf51c9a96739ff8fc85c225f71235c uu___121 uu___122 @x0 @x1 @x2 @x3 @x4)))
         ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(50,11-50,15)
         (or
          label_1
          ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(50,11-50,15)
          (= @x3 @x4)))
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

; QUERY ID: (FStar.Injection.inverse, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Injection.inverse (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.inverse_f@tok (Universe Universe) Term)
(declare-fun FStar.Tactics.Easy.easy (Universe Term Term) Term)
(declare-fun Tm_abs_96e32a90a3ce038e9e0436a6c2257362 (Universe Universe Term Term Term) Term)
; x: image_of i -> y: image_of i -> _: squash (inverse_f i x == inverse_f i y) -> squash (x == y)
(declare-fun Tm_arrow_8f8ef856760de4e888ae3b6029b845c6 (Universe Universe Term Term Term) Term)
; i: a @~> b -> y: image_of i -> Prims.GTot a
(declare-fun Tm_ghost_arrow_ef54e6a0e0bc4b0f4f80b1454bf423fe (Universe Universe) Term)
(declare-fun Tm_refine_4c7cb397ca5023c3d2a577b85a263348 (Universe Universe Term Term) Term)
(declare-fun
 Tm_refine_e3cf51c9a96739ff8fc85c225f71235c
 (Universe Universe Term Term Term Term Term)
 Term)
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
; Equation for FStar.Tactics.Easy.easy
;;; Fact-ids: Name FStar.Tactics.Easy.easy; Namespace FStar.Tactics.Easy
(assert
 (! ;; def=FStar.Tactics.Easy.fsti(27,4-27,8); use=FStar.Tactics.Easy.fsti(27,4-27,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Tactics.Easy.easy @u0 @x1 @x2) @x2)
    :pattern ((FStar.Tactics.Easy.easy @u0 @x1 @x2))
    :qid equation_FStar.Tactics.Easy.easy))
  :named equation_FStar.Tactics.Easy.easy))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___202 () Universe)
; universe local constant
(declare-fun uu___203 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(54,4-55,26); use=FStar.Injection.fsti(56,4-56,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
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
    :qid @kick_partial_app_e6ee6bc7d83b34ad53e96050e08ca43a))
  :named @kick_partial_app_e6ee6bc7d83b34ad53e96050e08ca43a))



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
    :qid @kick_partial_app_83cbdf8b5ed646305acc0bf7ded00975))
  :named @kick_partial_app_83cbdf8b5ed646305acc0bf7ded00975))




(declare-fun Tm_refine_1ae45a4103e13c3a03721e135ec96255 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(56,4-56,41)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_1ae45a4103e13c3a03721e135ec96255 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_1ae45a4103e13c3a03721e135ec96255 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ae45a4103e13c3a03721e135ec96255))
  :named refinement_kinding_Tm_refine_1ae45a4103e13c3a03721e135ec96255))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(56,4-56,41)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ae45a4103e13c3a03721e135ec96255 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(56,4-56,41)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.Injection.__proj__Mkinjection__item__f@tok @u3 @u2)
           (FStar.Injection.image_of @u2 @u3 @x4 @x5 @x6))
          @x4)
         (FStar.Injection.inverse @u2 @u3 @x4 @x5 @x6))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u3) @x4) @x5)
          @x6)
         @x7))
       @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1ae45a4103e13c3a03721e135ec96255 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_1ae45a4103e13c3a03721e135ec96255))
  :named refinement_interpretation_Tm_refine_1ae45a4103e13c3a03721e135ec96255))
; haseq for Tm_refine_1ae45a4103e13c3a03721e135ec96255
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(56,4-56,41)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_1ae45a4103e13c3a03721e135ec96255 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_1ae45a4103e13c3a03721e135ec96255 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_1ae45a4103e13c3a03721e135ec96255))
  :named haseqTm_refine_1ae45a4103e13c3a03721e135ec96255))










; Encoding query formula : forall (a: Type) (b: Type) (d: a @~> b) (x: a).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (any_result: b). d.f x == any_result ==> FStar.Functions.in_image d.f (d.f x)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (FStar.Injection.inverse d).f (d.f x) == x ==> p pure_result) ==>
;       (forall (any_result: b).
;           d.f x == any_result ==>
;           FStar.Functions.in_image d.f (d.f x) /\
;           (forall (return_val: FStar.Injection.image_of d).
;               return_val == d.f x ==>
;               d.f x == return_val ==>
;               (forall (any_result: a).
;                   (FStar.Injection.inverse d).f (d.f x) == any_result ==>
;                   d.f ((FStar.Injection.inverse d).f (d.f x)) == d.f x /\
;                   (forall (any_result: Prims.unit)
;                       (any_result: Prims.squash ((FStar.Injection.inverse d).f (d.f x) == x))
;                       (any_result: Prims.squash ((FStar.Injection.inverse d).f (d.f x) == x)).
;                       p any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lem_pat’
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
       (HasType @x0 (Tm_type uu___202))
       (HasType @x1 (Tm_type uu___203))
       (HasType @x2 (FStar.Injection.op_At_Tilde_Greater uu___202 uu___203 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Injection.fsti(56,4-56,41); use=FStar.Injection.fsti(56,4-56,41)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(56,4-56,41)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 @x1)
              ;; def=FStar.Injection.fsti(47,44-54,32); use=FStar.Injection.fsti(56,4-56,41)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203) @x0)
                  @x1)
                 @x2)
                @x3)
               @x5))
             ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(54,25-54,32)
             (or
              label_1
              ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(56,4-56,41)
              (Valid
               ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(56,4-56,41)
               (FStar.Functions.in_image
                uu___202
                uu___203
                @x0
                @x1
                (FStar.Injection.__proj__Mkinjection__item__f uu___202 uu___203 @x0 @x1 @x2)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203) @x0)
                   @x1)
                  @x2)
                 @x3)))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Injection.fsti(56,4-56,41)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=FStar.Injection.fsti(54,10-54,38); use=FStar.Injection.fsti(56,4-56,41)
               (or
                label_3
                ;; def=FStar.Injection.fsti(54,10-54,38); use=FStar.Injection.fsti(56,4-56,41)
                (=
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Injection.__proj__Mkinjection__item__f@tok uu___203 uu___202)
                     (FStar.Injection.image_of uu___202 uu___203 @x0 @x1 @x2))
                    @x0)
                   (FStar.Injection.inverse uu___202 uu___203 @x0 @x1 @x2))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                      @x0)
                     @x1)
                    @x2)
                   @x3))
                 @x3)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fsti(56,4-56,41)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fsti(56,4-56,41)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fsti(56,4-56,41)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Injection.fsti(56,4-56,41)
                (ApplyTT @x4 @x5)))
             :qid @query.4)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(56,4-56,41)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 @x1)
              ;; def=FStar.Injection.fsti(47,44-56,35); use=FStar.Injection.fsti(56,26-56,35)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203) @x0)
                  @x1)
                 @x2)
                @x3)
               @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fsti(56,4-56,41)
             (and
              ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(56,28-56,35)
              (or
               label_4
               ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(56,28-56,35)
               (Valid
                ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(56,28-56,35)
                (FStar.Functions.in_image
                 uu___202
                 uu___203
                 @x0
                 @x1
                 (FStar.Injection.__proj__Mkinjection__item__f uu___202 uu___203 @x0 @x1 @x2)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                     @x0)
                    @x1)
                   @x2)
                  @x3))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(56,4-56,41)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (FStar.Injection.image_of uu___202 uu___203 @x0 @x1 @x2))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(56,4-56,41)
                  (=
                   @x6
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                       @x0)
                      @x1)
                     @x2)
                    @x3))
                  ;; def=FStar.Injection.fsti(56,4-56,41); use=FStar.Injection.fsti(56,4-56,41)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                       @x0)
                      @x1)
                     @x2)
                    @x3)
                   @x6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(56,4-56,41)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 @x0)
                     ;; def=FStar.Injection.fsti(21,11-56,36); use=FStar.Injection.fsti(56,4-56,41)
                     (=
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Injection.__proj__Mkinjection__item__f@tok uu___203 uu___202)
                          (FStar.Injection.image_of uu___202 uu___203 @x0 @x1 @x2))
                         @x0)
                        (FStar.Injection.inverse uu___202 uu___203 @x0 @x1 @x2))
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                           @x0)
                          @x1)
                         @x2)
                        @x3))
                      @x7))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fsti(56,4-56,41)
                    (and
                     ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(56,39-56,41)
                     (or
                      label_5
                      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(56,39-56,41)
                      (=
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                           @x0)
                          @x1)
                         @x2)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Injection.__proj__Mkinjection__item__f@tok uu___203 uu___202)
                            (FStar.Injection.image_of uu___202 uu___203 @x0 @x1 @x2))
                           @x0)
                          (FStar.Injection.inverse uu___202 uu___203 @x0 @x1 @x2))
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                             @x0)
                            @x1)
                           @x2)
                          @x3)))
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (FStar.Injection.__proj__Mkinjection__item__f@tok uu___202 uu___203)
                           @x0)
                          @x1)
                         @x2)
                        @x3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(56,4-56,41)
                     (forall ((@x8 Term))
                      (! (implies
                        (HasType @x8 Prims.unit)
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(56,4-56,41)
                        (forall ((@x9 Term))
                         (! (implies
                           (HasType
                            @x9
                            (Tm_refine_1ae45a4103e13c3a03721e135ec96255
                             uu___202
                             uu___203
                             @x0
                             @x1
                             @x2
                             @x3))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(56,4-56,41)
                           (forall ((@x10 Term))
                            (! (implies
                              (HasType
                               @x10
                               (Tm_refine_1ae45a4103e13c3a03721e135ec96255
                                uu___202
                                uu___203
                                @x0
                                @x1
                                @x2
                                @x3))
                              ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(56,4-56,41)
                              (Valid
                               ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(56,4-56,41)
                               (ApplyTT @x4 @x10)))
                             :qid @query.10)))
                          :qid @query.9)))
                       :qid @query.8))))
                   :qid @query.7)))
                :qid @query.6))))
            :qid @query.5)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Injection.lem_pat, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
; universe local constant
(declare-fun uu___66 () Universe)
; universe local constant
(declare-fun uu___67 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_942e01cfc9919074a4e2528add19c610 (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(58,35-58,72); use=FStar.Injection.fsti(58,35-58,72)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_942e01cfc9919074a4e2528add19c610 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_942e01cfc9919074a4e2528add19c610 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_942e01cfc9919074a4e2528add19c610))
  :named refinement_kinding_Tm_refine_942e01cfc9919074a4e2528add19c610))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(58,35-58,72); use=FStar.Injection.fsti(58,35-58,72)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_942e01cfc9919074a4e2528add19c610 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Injection.injection @u2 @u3 @x4 @x5))
      ;; def=FStar.Injection.fsti(58,56-58,70); use=FStar.Injection.fsti(58,56-58,70)
      (Valid
       ;; def=FStar.Injection.fsti(58,56-58,70); use=FStar.Injection.fsti(58,56-58,70)
       (FStar.Functions.in_image
        @u2
        @u3
        @x4
        @x5
        (FStar.Injection.__proj__Mkinjection__item__f @u2 @u3 @x4 @x5 @x1)
        @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_942e01cfc9919074a4e2528add19c610 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_942e01cfc9919074a4e2528add19c610))
  :named refinement_interpretation_Tm_refine_942e01cfc9919074a4e2528add19c610))
; haseq for Tm_refine_942e01cfc9919074a4e2528add19c610
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(58,35-58,72); use=FStar.Injection.fsti(58,35-58,72)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_942e01cfc9919074a4e2528add19c610 @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Injection.injection @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_942e01cfc9919074a4e2528add19c610 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_942e01cfc9919074a4e2528add19c610))
  :named haseqTm_refine_942e01cfc9919074a4e2528add19c610))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (y: b)
;   (i: FStar.Injection.injection a b {FStar.Functions.in_image i.f y}).
;   (* - Could not prove post-condition *) FStar.Functions.in_image i.f y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Less_Tilde_Bar’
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
       (HasType @x0 (Tm_type uu___66))
       (HasType @x1 (Tm_type uu___67))
       (HasType @x2 @x1)
       (HasType @x3 (Tm_refine_942e01cfc9919074a4e2528add19c610 uu___66 uu___67 @x0 @x1 @x2)))
      ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(59,2-59,3)
      (or
       label_1
       ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(59,2-59,3)
       (Valid
        ;; def=FStar.Functions.fsti(21,6-21,18); use=FStar.Injection.fsti(59,2-59,3)
        (FStar.Functions.in_image
         uu___66
         uu___67
         @x0
         @x1
         (FStar.Injection.__proj__Mkinjection__item__f uu___66 uu___67 @x0 @x1 @x3)
         @x2))))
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

; QUERY ID: (FStar.Injection.op_Less_Tilde_Bar, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Pervasives.Native.Mktuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple2_@_b (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple2
    (FStar.Pervasives.Native.Mktuple2_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple2_@_2 __@x0)))))
; Assumption: FStar.Pervasives.Native.tuple2__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple2__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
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
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 @x8)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple2))
  :named data_elim_FStar.Pervasives.Native.Mktuple2))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple2@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Pervasives.Native.Mktuple2 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple2_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple2_@1 @x1))
      (= @x4 (FStar.Pervasives.Native.Mktuple2_@_a @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple2_@_b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple2))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.1))
   ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.Native.tuple2@tok.2)))
  :named kinding_FStar.Pervasives.Native.tuple2@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@0 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@1 (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_1
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_2
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_a
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple2_@_b
      (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple2_@_b))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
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
      (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Pervasives.Native.tuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple2))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple2))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.Native.tuple2@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple2@tok))
(push) ;; push{1
; universe local constant
(declare-fun uu___247 () Universe)
; universe local constant
(declare-fun uu___248 () Universe)
; universe local constant
(declare-fun uu___249 () Universe)
; universe local constant
(declare-fun uu___250 () Universe)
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
    :qid @kick_partial_app_f22d340115bc46c0e0a4a20b61949328))
  :named @kick_partial_app_f22d340115bc46c0e0a4a20b61949328))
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
    :qid @kick_partial_app_67e3dce30fb84591b8a50ae0f75c3325))
  :named @kick_partial_app_67e3dce30fb84591b8a50ae0f75c3325))


(declare-fun
 Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (HasType
     (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7))
  :named refinement_kinding_Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
      (=
       (let ((@lb14 @x12))
        (FStar.Pervasives.Native.Mktuple2
         @u2
         @u3
         @x6
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u4 @u2) @x8) @x6)
           @x9)
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb14))
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u5 @u3) @x10) @x7)
           @x11)
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb14))))
       (let ((@lb14 @x13))
        (FStar.Pervasives.Native.Mktuple2
         @u2
         @u3
         @x6
         @x7
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u4 @u2) @x8) @x6)
           @x9)
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb14))
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u5 @u3) @x10) @x7)
           @x11)
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb14)))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13)))
    :qid refinement_interpretation_Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7))
  :named refinement_interpretation_Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7))
; haseq for Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7
         @u0
         @u1
         @u2
         @u3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11))))
    :qid haseqTm_refine_9d998d53250bd80c8a8febf57cfbc3e7))
  :named haseqTm_refine_9d998d53250bd80c8a8febf57cfbc3e7))






; x: 'a & 'b ->     y: 'a & 'b ->     _:       squash ((let a, b = x in             i1.f a, i2.f b) ==           (let a, b = y in             i1.f a, i2.f b))   -> squash (x == y)
(declare-fun
 Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; kinding_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b))
  :named kinding_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11)))
    :qid FStar.Injection_pre_typing_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b))
  :named FStar.Injection_pre_typing_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b))
; interpretation_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
      (forall ((@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType
           @x13
           (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7
            @u5
            @u6
            @u1
            @u2
            @x7
            @x8
            @x3
            @x9
            @x4
            @x10
            @x11
            @x12)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13)
          (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u1 @u2 @x11 @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13))
        :qid FStar.Injection_interpretation_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Injection_interpretation_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b.2))
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(63,2-64,16)
      (forall ((@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT @x0 @x11) @x12))
        :qid FStar.Injection_interpretation_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b.3))))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Injection_interpretation_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b))
  :named FStar.Injection_interpretation_Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b))
; Encoding query formula : forall ('a: Type) ('b: Type) ('c: Type) ('d: Type) (i1: 'a @~> 'c) (i2: 'b @~> 'd).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == 'a & 'b ==>
;     (forall (return_val: Type).
;         return_val == 'c & 'd ==>
;         (forall (any_result: Type).
;             (
;                   x: 'a & 'b ->
;                   y: 'a & 'b ->
;                   _:
;                     Prims.squash ((let a, b = x in
;                           i1.f a, i2.f b) ==
;                         (let a, b = y in
;                           i1.f a, i2.f b))
;                 -> Prims.squash (x == y)) ==
;             any_result ==>
;             (forall (x: 'a & 'b)
;                 (y: 'a & 'b)
;                 (_:
;                 Prims.squash ((let a, b = x in
;                       i1.f a, i2.f b) ==
;                     (let a, b = y in
;                       i1.f a, i2.f b))).
;                 (* - Could not prove post-condition *) x == y)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_prod’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___247))
       (HasType @x1 (Tm_type uu___248))
       (HasType @x2 (Tm_type uu___249))
       (HasType @x3 (Tm_type uu___250))
       (HasType @x4 (FStar.Injection.op_At_Tilde_Greater uu___247 uu___249 @x0 @x2))
       (HasType @x5 (FStar.Injection.op_At_Tilde_Greater uu___248 uu___250 @x1 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(63,2-64,16)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max uu___247 uu___248)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(63,2-64,16)
          (= @x6 (FStar.Pervasives.Native.tuple2 uu___247 uu___248 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(63,2-64,16)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___249 uu___250)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(63,2-64,16)
             (= @x7 (FStar.Pervasives.Native.tuple2 uu___249 uu___250 @x2 @x3)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(63,2-64,16)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 (Tm_type (U_max uu___247 uu___248)))
                ;; def=FStar.Tactics.Easy.fsti(27,11-27,12); use=FStar.Injection.fsti(63,2-64,16)
                (=
                 (Tm_arrow_6deb5d22dd9baf9dcabfa618528b6d3b
                  uu___247
                  uu___248
                  @x0
                  @x1
                  uu___249
                  uu___250
                  @x2
                  @x3
                  @x4
                  @x5)
                 @x8))
               ;; def=FStar.Injection.fsti(63,2-64,16); use=FStar.Injection.fsti(63,2-64,16)
               (forall ((@x9 Term) (@x10 Term) (@x11 Term))
                (! (implies
                  (and
                   (HasType @x9 (FStar.Pervasives.Native.tuple2 uu___247 uu___248 @x0 @x1))
                   (HasType @x10 (FStar.Pervasives.Native.tuple2 uu___247 uu___248 @x0 @x1))
                   (HasType
                    @x11
                    (Tm_refine_9d998d53250bd80c8a8febf57cfbc3e7
                     uu___249
                     uu___250
                     uu___247
                     uu___248
                     @x2
                     @x3
                     @x0
                     @x4
                     @x1
                     @x5
                     @x9
                     @x10)))
                  ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(64,11-64,15)
                  (or
                   label_1
                   ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(64,11-64,15)
                   (= @x9 @x10)))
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

; QUERY ID: (FStar.Injection.inj_prod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
; universe local constant
(declare-fun uu___271 () Universe)
; universe local constant
(declare-fun uu___272 () Universe)
; universe local constant
(declare-fun uu___273 () Universe)
; universe local constant
(declare-fun uu___274 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: either 'a 'b -> Prims.GTot (either 'c 'd)
(declare-fun
 Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
 (Universe Universe Term Term Universe Universe Term Term)
 Term)
; kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
     (Tm_type (U_max (U_max (U_max @u0 @u5) @u4) @u1)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u0 @u5) @u4) @u1))))
    :qid kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
  :named kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9)))
    :qid FStar.Injection_pre_typing_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
  :named FStar.Injection_pre_typing_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
; interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8))
     ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,2-70,16)
     (forall ((@x9 Term))
      (! (implies
        (HasType @x9 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
        (HasType (ApplyTT @x0 @x9) (FStar.Pervasives.either @u5 @u6 @x7 @x8)))
       :pattern ((ApplyTT @x0 @x9))
       :qid FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3.1)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8)))
    :qid FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
  :named FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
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
    :qid @kick_partial_app_8cd86fe88cd7ed3550433d5bddc53aa0))
  :named @kick_partial_app_8cd86fe88cd7ed3550433d5bddc53aa0))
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
    :qid @kick_partial_app_41f5d05b9b426f477094da0149052cff))
  :named @kick_partial_app_41f5d05b9b426f477094da0149052cff))






(declare-fun
 Tm_refine_110d3780c35cb134ed4a9dff44db78c9
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (HasType
     (Tm_refine_110d3780c35cb134ed4a9dff44db78c9 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_110d3780c35cb134ed4a9dff44db78c9 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_110d3780c35cb134ed4a9dff44db78c9))
  :named refinement_kinding_Tm_refine_110d3780c35cb134ed4a9dff44db78c9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_110d3780c35cb134ed4a9dff44db78c9
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (=
       (let ((@lb14 @x12))
        (ite
         (is-FStar.Pervasives.Inl @lb14)
         (FStar.Pervasives.Inl
          @u2
          @u3
          @x6
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u4 @u2) @x8) @x6)
            @x9)
           (FStar.Pervasives.Inl_@v @lb14)))
         (ite
          (is-FStar.Pervasives.Inr @lb14)
          (FStar.Pervasives.Inr
           @u2
           @u3
           @x6
           @x7
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u5 @u3) @x10) @x7)
             @x11)
            (FStar.Pervasives.Inr_@v @lb14)))
          Tm_unit)))
       (let ((@lb14 @x13))
        (ite
         (is-FStar.Pervasives.Inl @lb14)
         (FStar.Pervasives.Inl
          @u2
          @u3
          @x6
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u4 @u2) @x8) @x6)
            @x9)
           (FStar.Pervasives.Inl_@v @lb14)))
         (ite
          (is-FStar.Pervasives.Inr @lb14)
          (FStar.Pervasives.Inr
           @u2
           @u3
           @x6
           @x7
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u5 @u3) @x10) @x7)
             @x11)
            (FStar.Pervasives.Inr_@v @lb14)))
          Tm_unit))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_110d3780c35cb134ed4a9dff44db78c9
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13)))
    :qid refinement_interpretation_Tm_refine_110d3780c35cb134ed4a9dff44db78c9))
  :named refinement_interpretation_Tm_refine_110d3780c35cb134ed4a9dff44db78c9))
; haseq for Tm_refine_110d3780c35cb134ed4a9dff44db78c9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_110d3780c35cb134ed4a9dff44db78c9 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_110d3780c35cb134ed4a9dff44db78c9
         @u0
         @u1
         @u2
         @u3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11))))
    :qid haseqTm_refine_110d3780c35cb134ed4a9dff44db78c9))
  :named haseqTm_refine_110d3780c35cb134ed4a9dff44db78c9))






; x: either 'a 'b ->     y: either 'a 'b ->     _:       squash ((match x with             | FStar.Pervasives.Inl a -> Inl (i1.f a)             | FStar.Pervasives.Inr b -> Inr (i2.f b)) ==           (match y with             | FStar.Pervasives.Inl a -> Inl (i1.f a)             | FStar.Pervasives.Inr b -> Inr (i2.f b)))   -> squash (x == y)
(declare-fun
 Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; kinding_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b))
  :named kinding_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@u6 Universe)
     (@u7 Universe)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b @u2 @u3 @x4 @x5 @u6 @u7 @x8 @x9 @x10 @x11)))
    :qid FStar.Injection_pre_typing_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b))
  :named FStar.Injection_pre_typing_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b))
; interpretation_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType
           @x13
           (Tm_refine_110d3780c35cb134ed4a9dff44db78c9
            @u5
            @u6
            @u1
            @u2
            @x7
            @x8
            @x3
            @x9
            @x4
            @x10
            @x11
            @x12)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13)
          (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u1 @u2 @x11 @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13))
        :qid FStar.Injection_interpretation_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Injection_interpretation_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b.2))
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT @x0 @x11) @x12))
        :qid FStar.Injection_interpretation_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b.3))))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Injection_interpretation_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b))
  :named FStar.Injection_interpretation_Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b))



(declare-fun
 Tm_abs_298b6982762f7bcb2ad7a63379f70b09
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; typing_Tm_abs_298b6982762f7bcb2ad7a63379f70b09
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(69,6-69,64); use=FStar.Injection.fsti(69,6-69,64)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7))
    :pattern ((Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
  :named typing_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
; interpretation_Tm_abs_298b6982762f7bcb2ad7a63379f70b09
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(69,6-69,64); use=FStar.Injection.fsti(69,6-69,64)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     (let ((@lb11 @x0))
      (ite
       (is-FStar.Pervasives.Inl @lb11)
       (FStar.Pervasives.Inl
        @u5
        @u6
        @x7
        @x8
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u1 @u5) @x3) @x7)
          @x9)
         (FStar.Pervasives.Inl_@v @lb11)))
       (ite
        (is-FStar.Pervasives.Inr @lb11)
        (FStar.Pervasives.Inr
         @u5
         @u6
         @x7
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u6) @x4) @x8)
           @x10)
          (FStar.Pervasives.Inr_@v @lb11)))
        Tm_unit))))
    :pattern
     ((ApplyTT
       (Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
  :named interpretation_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
; Encoding query formula : forall ('a: Type) ('b: Type) ('c: Type) ('d: Type) (i1: 'a @~> 'c) (i2: 'b @~> 'd).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == FStar.Pervasives.either 'a 'b ==>
;     (forall (return_val: Type).
;         return_val == FStar.Pervasives.either 'c 'd ==>
;         (forall (_: FStar.Pervasives.either 'a 'b).
;             (* - Could not prove post-condition *)
;             forall (k: Prims.pure_post (FStar.Pervasives.either 'c 'd)).
;               (forall (x: FStar.Pervasives.either 'c 'd). {:pattern Prims.guard_free (k x)} k x) ==>
;               ~(Inl? _) /\ ~(Inr? _) ==> Prims.l_False) /\
;         (forall (any_result:
;             (_: FStar.Pervasives.either 'a 'b -> Prims.GTot (FStar.Pervasives.either 'c 'd))).
;             (fun _ ->
;                 (match _ with
;                   | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.f a)
;                   | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.f b))
;                 <:
;                 FStar.Pervasives.either 'c 'd) ==
;             any_result ==>
;             (forall (x: FStar.Pervasives.either 'a 'b)
;                 (y: FStar.Pervasives.either 'a 'b)
;                 (k: Prims.pure_post (FStar.Pervasives.either 'c 'd)).
;                 (forall (x: FStar.Pervasives.either 'c 'd). {:pattern Prims.guard_free (k x)}
;                     ((match x with
;                         | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.f a)
;                         | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.f b)) ==
;                       x ==>
;                       (forall (k: Prims.pure_post (FStar.Pervasives.either 'c 'd)).
;                           (forall (x: FStar.Pervasives.either 'c 'd).
;                               {:pattern Prims.guard_free (k x)}
;                               k x) ==>
;                           ~(Inl? y) /\ ~(Inr? y) ==> Prims.l_False)) ==>
;                     k x) ==>
;                 (~(Inl? x) /\ ~(Inr? x) ==> Prims.l_False) /\
;                 (forall (b: 'a).
;                     x == FStar.Pervasives.Inl b ==>
;                     (forall (any_result: FStar.Pervasives.either 'c 'd). k any_result)) /\
;                 (~(Inl? x) ==>
;                   (forall (b: 'b).
;                       x == FStar.Pervasives.Inr b ==>
;                       (forall (any_result: FStar.Pervasives.either 'c 'd). k any_result)))) /\
;             (forall (any_result: Type).
;                 (
;                       x: FStar.Pervasives.either 'a 'b ->
;                       y: FStar.Pervasives.either 'a 'b ->
;                       _:
;                         Prims.squash ((match x with
;                               | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.f a)
;                               | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.f b)) ==
;                             (match y with
;                               | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.f a)
;                               | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.f b)))
;                     -> Prims.squash (x == y)) ==
;                 any_result ==>
;                 (forall (x: FStar.Pervasives.either 'a 'b)
;                     (y: FStar.Pervasives.either 'a 'b)
;                     (k: Prims.pure_post (FStar.Pervasives.either 'c 'd)).
;                     (forall (x: FStar.Pervasives.either 'c 'd). {:pattern Prims.guard_free (k x)}
;                         ((match x with
;                             | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.f a)
;                             | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.f b)) ==
;                           x ==>
;                           (forall (k: Prims.pure_post (FStar.Pervasives.either 'c 'd)).
;                               (forall (x: FStar.Pervasives.either 'c 'd).
;                                   {:pattern Prims.guard_free (k x)}
;                                   k x) ==>
;                               ~(Inl? y) /\ ~(Inr? y) ==> Prims.l_False)) ==>
;                         k x) ==>
;                     (~(Inl? x) /\ ~(Inr? x) ==> Prims.l_False) /\
;                     (forall (b: 'a).
;                         x == FStar.Pervasives.Inl b ==>
;                         (forall (any_result: FStar.Pervasives.either 'c 'd). k any_result)) /\
;                     (~(Inl? x) ==>
;                       (forall (b: 'b).
;                           x == FStar.Pervasives.Inr b ==>
;                           (forall (any_result: FStar.Pervasives.either 'c 'd). k any_result)))) /\
;                 (forall (x: FStar.Pervasives.either 'a 'b)
;                     (y: FStar.Pervasives.either 'a 'b)
;                     (_:
;                     Prims.squash ((match x with
;                           | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.f a)
;                           | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.f b)) ==
;                         (match y with
;                           | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.f a)
;                           | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.f b)))).
;                     (* - Could not prove post-condition *) x == y))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_either’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___271))
       (HasType @x1 (Tm_type uu___272))
       (HasType @x2 (Tm_type uu___273))
       (HasType @x3 (Tm_type uu___274))
       (HasType @x4 (FStar.Injection.op_At_Tilde_Greater uu___271 uu___273 @x0 @x2))
       (HasType @x5 (FStar.Injection.op_At_Tilde_Greater uu___272 uu___274 @x1 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max uu___271 uu___272)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(69,2-70,16)
          (= @x6 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(69,2-70,16)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___273 uu___274)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(69,2-70,16)
             (= @x7 (FStar.Pervasives.either uu___273 uu___274 @x2 @x3)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fsti(69,2-70,16)
            (and
             ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
             (forall ((@x8 Term))
              (! (implies
                (HasType @x8 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1))
                ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType
                     @x9
                     (Prims.pure_post
                      (U_max uu___273 uu___274)
                      (FStar.Pervasives.either uu___273 uu___274 @x2 @x3)))
                    ;; def=Prims.fst(368,29-368,90); use=FStar.Injection.fsti(69,6-69,64)
                    (forall ((@x10 Term))
                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(69,6-69,64)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(69,6-69,64)
                       (ApplyTT @x9 @x10))
                      :pattern ((ApplyTT @x9 @x10))
                      :qid @query.5))
                    ;; def=FStar.Injection.fsti(69,7-69,63); use=FStar.Injection.fsti(69,7-69,63)
                    (not
                     ;; def=FStar.Injection.fsti(69,7-69,63); use=FStar.Injection.fsti(69,7-69,63)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___271 uu___272 @x0 @x1 @x8)))
                    ;; def=FStar.Injection.fsti(69,7-69,63); use=FStar.Injection.fsti(69,7-69,63)
                    (not
                     ;; def=FStar.Injection.fsti(69,7-69,63); use=FStar.Injection.fsti(69,7-69,63)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr uu___271 uu___272 @x0 @x1 @x8))))
                   label_1)
                  :qid @query.4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(69,2-70,16)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType
                  @x8
                  (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
                   uu___271
                   uu___272
                   @x0
                   @x1
                   uu___273
                   uu___274
                   @x2
                   @x3))
                 ;; def=FStar.Injection.fsti(19,2-69,64); use=FStar.Injection.fsti(69,2-70,16)
                 (=
                  (Tm_abs_298b6982762f7bcb2ad7a63379f70b09
                   uu___271
                   uu___272
                   @x0
                   @x1
                   uu___273
                   uu___274
                   @x2
                   @x3
                   @x4
                   @x5)
                  @x8))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fsti(69,2-70,16)
                (and
                 ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                 (forall ((@x9 Term) (@x10 Term) (@x11 Term))
                  (! (implies
                    (and
                     (HasType @x9 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1))
                     (HasType @x10 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1))
                     (HasType
                      @x11
                      (Prims.pure_post
                       (U_max uu___273 uu___274)
                       (FStar.Pervasives.either uu___273 uu___274 @x2 @x3)))
                     ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                     (forall ((@x12 Term))
                      (! (implies
                        (implies
                         ;; def=Prims.fst(160,41-160,42); use=FStar.Injection.fsti(69,2-70,16)
                         (=
                          (let ((@lb13 @x9))
                           (ite
                            (is-FStar.Pervasives.Inl @lb13)
                            (FStar.Pervasives.Inl
                             uu___273
                             uu___274
                             @x2
                             @x3
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Injection.__proj__Mkinjection__item__f@tok uu___271 uu___273)
                                 @x0)
                                @x2)
                               @x4)
                              (FStar.Pervasives.Inl_@v @lb13)))
                            (ite
                             (is-FStar.Pervasives.Inr @lb13)
                             (FStar.Pervasives.Inr
                              uu___273
                              uu___274
                              @x2
                              @x3
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Injection.__proj__Mkinjection__item__f@tok
                                   uu___272
                                   uu___274)
                                  @x1)
                                 @x3)
                                @x5)
                               (FStar.Pervasives.Inr_@v @lb13)))
                             Tm_unit)))
                          @x12)
                         ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                         (forall ((@x13 Term))
                          (! (implies
                            (and
                             (HasType
                              @x13
                              (Prims.pure_post
                               (U_max uu___273 uu___274)
                               (FStar.Pervasives.either uu___273 uu___274 @x2 @x3)))
                             ;; def=Prims.fst(368,29-368,90); use=FStar.Injection.fsti(69,2-70,16)
                             (forall ((@x14 Term))
                              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(69,2-70,16)
                               (Valid
                                ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(69,2-70,16)
                                (ApplyTT @x13 @x14))
                               :pattern ((ApplyTT @x13 @x14))
                               :qid @query.10))
                             ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(69,2-70,16)
                             (not
                              ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(69,2-70,16)
                              (BoxBool_proj_0
                               (FStar.Pervasives.uu___is_Inl uu___271 uu___272 @x0 @x1 @x10)))
                             ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(69,2-70,16)
                             (not
                              ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(69,2-70,16)
                              (BoxBool_proj_0
                               (FStar.Pervasives.uu___is_Inr uu___271 uu___272 @x0 @x1 @x10))))
                            label_2)
                           :qid @query.9)))
                        ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(69,2-70,16)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(69,2-70,16)
                         (ApplyTT @x11 @x12)))
                       :weight 0
                       :pattern ((ApplyTT @x11 @x12))
                       :qid @query.8)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fsti(69,2-70,16)
                    (and
                     (implies
                      ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(69,2-70,16)
                      (and
                       ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(69,2-70,16)
                       (not
                        ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(69,2-70,16)
                        (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___271 uu___272 @x0 @x1 @x9)))
                       ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(69,2-70,16)
                       (not
                        ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(69,2-70,16)
                        (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr uu___271 uu___272 @x0 @x1 @x9))))
                      label_3)
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Injection.fsti(69,2-70,16)
                     (forall ((@x12 Term))
                      (! (implies
                        (and
                         (HasType @x12 @x0)
                         ;; def=FStar.Injection.fsti(21,11-69,23); use=FStar.Injection.fsti(69,2-70,16)
                         (= @x9 (FStar.Pervasives.Inl uu___271 uu___272 @x0 @x1 @x12)))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(69,2-70,16)
                        (forall ((@x13 Term))
                         (! (implies
                           (HasType @x13 (FStar.Pervasives.either uu___273 uu___274 @x2 @x3))
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(69,2-70,16)
                           (Valid
                            ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(69,2-70,16)
                            (ApplyTT @x11 @x13)))
                          :qid @query.12)))
                       :qid @query.11))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=FStar.Injection.fsti(69,2-70,16)
                      (not
                       ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(69,2-70,16)
                       (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___271 uu___272 @x0 @x1 @x9)))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.Injection.fsti(69,2-70,16)
                      (forall ((@x12 Term))
                       (! (implies
                         (and
                          (HasType @x12 @x1)
                          ;; def=FStar.Injection.fsti(21,11-69,47); use=FStar.Injection.fsti(69,2-70,16)
                          (= @x9 (FStar.Pervasives.Inr uu___271 uu___272 @x0 @x1 @x12)))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(69,2-70,16)
                         (forall ((@x13 Term))
                          (! (implies
                            (HasType @x13 (FStar.Pervasives.either uu___273 uu___274 @x2 @x3))
                            ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(69,2-70,16)
                            (Valid
                             ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(69,2-70,16)
                             (ApplyTT @x11 @x13)))
                           :qid @query.14)))
                        :qid @query.13)))))
                   :qid @query.7))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(69,2-70,16)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 (Tm_type (U_max uu___271 uu___272)))
                     ;; def=FStar.Tactics.Easy.fsti(27,11-27,12); use=FStar.Injection.fsti(69,2-70,16)
                     (=
                      (Tm_arrow_dba09d8e99e9d70f7b89561b6d58923b
                       uu___271
                       uu___272
                       @x0
                       @x1
                       uu___273
                       uu___274
                       @x2
                       @x3
                       @x4
                       @x5)
                      @x9))
                    ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                    (and
                     ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                     (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1))
                         (HasType @x11 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1))
                         (HasType
                          @x12
                          (Prims.pure_post
                           (U_max uu___273 uu___274)
                           (FStar.Pervasives.either uu___273 uu___274 @x2 @x3)))
                         ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                         (forall ((@x13 Term))
                          (! (implies
                            (implies
                             ;; def=Prims.fst(160,41-160,42); use=FStar.Injection.fsti(70,11-70,15)
                             (=
                              (let ((@lb14 @x10))
                               (ite
                                (is-FStar.Pervasives.Inl @lb14)
                                (FStar.Pervasives.Inl
                                 uu___273
                                 uu___274
                                 @x2
                                 @x3
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (FStar.Injection.__proj__Mkinjection__item__f@tok
                                      uu___271
                                      uu___273)
                                     @x0)
                                    @x2)
                                   @x4)
                                  (FStar.Pervasives.Inl_@v @lb14)))
                                (ite
                                 (is-FStar.Pervasives.Inr @lb14)
                                 (FStar.Pervasives.Inr
                                  uu___273
                                  uu___274
                                  @x2
                                  @x3
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Injection.__proj__Mkinjection__item__f@tok
                                       uu___272
                                       uu___274)
                                      @x1)
                                     @x3)
                                    @x5)
                                   (FStar.Pervasives.Inr_@v @lb14)))
                                 Tm_unit)))
                              @x13)
                             ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                             (forall ((@x14 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x14
                                  (Prims.pure_post
                                   (U_max uu___273 uu___274)
                                   (FStar.Pervasives.either uu___273 uu___274 @x2 @x3)))
                                 ;; def=Prims.fst(368,29-368,90); use=FStar.Injection.fsti(70,11-70,15)
                                 (forall ((@x15 Term))
                                  (! ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(70,11-70,15)
                                   (Valid
                                    ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(70,11-70,15)
                                    (ApplyTT @x14 @x15))
                                   :pattern ((ApplyTT @x14 @x15))
                                   :qid @query.19))
                                 ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(70,11-70,15)
                                 (not
                                  ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(70,11-70,15)
                                  (BoxBool_proj_0
                                   (FStar.Pervasives.uu___is_Inl uu___271 uu___272 @x0 @x1 @x11)))
                                 ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(70,11-70,15)
                                 (not
                                  ;; def=FStar.Injection.fsti(21,18-21,19); use=FStar.Injection.fsti(70,11-70,15)
                                  (BoxBool_proj_0
                                   (FStar.Pervasives.uu___is_Inr uu___271 uu___272 @x0 @x1 @x11))))
                                label_4)
                               :qid @query.18)))
                            ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(70,11-70,15)
                            (Valid
                             ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(70,11-70,15)
                             (ApplyTT @x12 @x13)))
                           :weight 0
                           :pattern ((ApplyTT @x12 @x13))
                           :qid @query.17)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Injection.fsti(70,11-70,15)
                        (and
                         (implies
                          ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(70,11-70,15)
                          (and
                           ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(70,11-70,15)
                           (not
                            ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(70,11-70,15)
                            (BoxBool_proj_0
                             (FStar.Pervasives.uu___is_Inl uu___271 uu___272 @x0 @x1 @x10)))
                           ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(70,11-70,15)
                           (not
                            ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(70,11-70,15)
                            (BoxBool_proj_0
                             (FStar.Pervasives.uu___is_Inr uu___271 uu___272 @x0 @x1 @x10))))
                          label_5)
                         ;; def=Prims.fst(381,28-381,49); use=FStar.Injection.fsti(70,11-70,15)
                         (forall ((@x13 Term))
                          (! (implies
                            (and
                             (HasType @x13 @x0)
                             ;; def=FStar.Injection.fsti(21,11-69,23); use=FStar.Injection.fsti(70,11-70,15)
                             (= @x10 (FStar.Pervasives.Inl uu___271 uu___272 @x0 @x1 @x13)))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(70,11-70,15)
                            (forall ((@x14 Term))
                             (! (implies
                               (HasType @x14 (FStar.Pervasives.either uu___273 uu___274 @x2 @x3))
                               ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(70,11-70,15)
                               (Valid
                                ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(70,11-70,15)
                                (ApplyTT @x12 @x14)))
                              :qid @query.21)))
                           :qid @query.20))
                         (implies
                          ;; def=Prims.fst(355,19-355,21); use=FStar.Injection.fsti(70,11-70,15)
                          (not
                           ;; def=FStar.Injection.fsti(21,11-21,12); use=FStar.Injection.fsti(70,11-70,15)
                           (BoxBool_proj_0
                            (FStar.Pervasives.uu___is_Inl uu___271 uu___272 @x0 @x1 @x10)))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.Injection.fsti(70,11-70,15)
                          (forall ((@x13 Term))
                           (! (implies
                             (and
                              (HasType @x13 @x1)
                              ;; def=FStar.Injection.fsti(21,11-69,47); use=FStar.Injection.fsti(70,11-70,15)
                              (= @x10 (FStar.Pervasives.Inr uu___271 uu___272 @x0 @x1 @x13)))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Injection.fsti(70,11-70,15)
                             (forall ((@x14 Term))
                              (! (implies
                                (HasType @x14 (FStar.Pervasives.either uu___273 uu___274 @x2 @x3))
                                ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(70,11-70,15)
                                (Valid
                                 ;; def=Prims.fst(419,90-419,102); use=FStar.Injection.fsti(70,11-70,15)
                                 (ApplyTT @x12 @x14)))
                               :qid @query.23)))
                            :qid @query.22)))))
                       :qid @query.16))
                     ;; def=FStar.Injection.fsti(69,2-70,16); use=FStar.Injection.fsti(69,2-70,16)
                     (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1))
                         (HasType @x11 (FStar.Pervasives.either uu___271 uu___272 @x0 @x1))
                         (HasType
                          @x12
                          (Tm_refine_110d3780c35cb134ed4a9dff44db78c9
                           uu___273
                           uu___274
                           uu___271
                           uu___272
                           @x2
                           @x3
                           @x0
                           @x4
                           @x1
                           @x5
                           @x10
                           @x11)))
                        ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(70,11-70,15)
                        (or
                         label_6
                         ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(70,11-70,15)
                         (= @x10 @x11)))
                       :qid @query.24))))
                   :qid @query.15))))
               :qid @query.6))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Injection.inj_either, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Injection.oo (Universe Universe Universe Term Term Term Term Term) Term)
(declare-fun FStar.Injection.oo@tok (Universe Universe Universe) Term)
(declare-fun Tm_abs_51504a7914c354287ba52771935b3a00 (Term Term Universe Universe Term Term) Term)
; g: (_: b -> Prims.GTot c) -> f: (_: a -> Prims.GTot b) -> _: a -> Prims.GTot c
(declare-fun Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac (Universe Universe Universe) Term)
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
; interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u1 @u2 @u3))
     (and
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x5 @x6 @u2 @u3))
          (HasType @x8 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8)
          (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x6 @u1 @u3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.2))
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.3))
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.4))
      ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x5 @x6 @u2 @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u1 @u2 @u3)))
    :qid FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
  :named FStar.Injection_interpretation_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
; Equation for FStar.Injection.oo
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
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
     (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_abs_51504a7914c354287ba52771935b3a00 @x3 @x5 @u0 @u2 @x6 @x7))
    :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Injection.oo))
  :named equation_FStar.Injection.oo))
; function token typing
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.Injection.oo@tok @u0 @u1 @u2)
     (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u0 @u1 @u2))
    :pattern ((FStar.Injection.oo@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.Injection.oo))
  :named function_token_typing_FStar.Injection.oo))
; interpretation_Tm_abs_51504a7914c354287ba52771935b3a00
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,77-14,84); use=FStar.Injection.fsti(14,77-14,84)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_51504a7914c354287ba52771935b3a00 @x1 @x2 @u3 @u4 @x5 @x6) @x0)
     (ApplyTT @x5 (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_51504a7914c354287ba52771935b3a00 @x1 @x2 @u3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_51504a7914c354287ba52771935b3a00))
  :named interpretation_Tm_abs_51504a7914c354287ba52771935b3a00))
; kinding_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,8-14,15); use=FStar.Injection.fsti(14,21-14,50)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
  :named kinding_Tm_arrow_ca06789efdb0f55fa1c3f4d5a45429ac))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
        @x7)
       (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
         @x7))
      :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.Injection.oo.1))
    :pattern ((FStar.Injection.oo@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.Injection.oo))
  :named token_correspondence_FStar.Injection.oo))
; free var typing
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,4-14,6); use=FStar.Injection.fsti(14,4-14,6)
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
      (HasType @x6 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x4 @x5 @u1 @u2))
      (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u0 @u1)))
     (HasType
      (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x5 @u0 @u2)))
    :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Injection.oo))
  :named typing_FStar.Injection.oo))
; typing_Tm_abs_51504a7914c354287ba52771935b3a00
;;; Fact-ids: Name FStar.Injection.oo; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(14,77-14,84); use=FStar.Injection.fsti(14,77-14,84)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_51504a7914c354287ba52771935b3a00 @x0 @x1 @u2 @u3 @x4 @x5)
     (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_51504a7914c354287ba52771935b3a00 @x0 @x1 @u2 @u3 @x4 @x5))
    :qid typing_Tm_abs_51504a7914c354287ba52771935b3a00))
  :named typing_Tm_abs_51504a7914c354287ba52771935b3a00))
(push) ;; push{1
; universe local constant
(declare-fun uu___149 () Universe)
; universe local constant
(declare-fun uu___150 () Universe)
; universe local constant
(declare-fun uu___151 () Universe)
(declare-fun label_1 () Bool)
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
     (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
      @x7))
    :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_f6cf5120a05ae6de8a659831d78a9519))
  :named @kick_partial_app_f6cf5120a05ae6de8a659831d78a9519))

(declare-fun
 Tm_refine_728ca464818929cac990dc95cc225f9a
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_728ca464818929cac990dc95cc225f9a))
  :named refinement_kinding_Tm_refine_728ca464818929cac990dc95cc225f9a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u3 @u4 @u2) @x5) @x6) @x7)
          (FStar.Injection.__proj__Mkinjection__item__f @u4 @u2 @x6 @x7 @x8))
         (FStar.Injection.__proj__Mkinjection__item__f @u3 @u4 @x5 @x6 @x9))
        @x10)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u3 @u4 @u2) @x5) @x6) @x7)
          (FStar.Injection.__proj__Mkinjection__item__f @u4 @u2 @x6 @x7 @x8))
         (FStar.Injection.__proj__Mkinjection__item__f @u3 @u4 @x5 @x6 @x9))
        @x11))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_728ca464818929cac990dc95cc225f9a))
  :named refinement_interpretation_Tm_refine_728ca464818929cac990dc95cc225f9a))
; haseq for Tm_refine_728ca464818929cac990dc95cc225f9a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_728ca464818929cac990dc95cc225f9a))
  :named haseqTm_refine_728ca464818929cac990dc95cc225f9a))
; Encoding query formula : forall ('a: Type) ('b: Type) ('c: Type) (i1: 'a @~> 'b) (i2: 'b @~> 'c).
;   (* - Could not prove post-condition *)
;   forall (x: 'a)
;     (y: 'a)
;     (_: Prims.squash (FStar.Injection.oo i2.f i1.f x == FStar.Injection.oo i2.f i1.f y)).
;     (* - Could not prove post-condition *) x == y
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inj_comp’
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
       (HasType @x0 (Tm_type uu___149))
       (HasType @x1 (Tm_type uu___150))
       (HasType @x2 (Tm_type uu___151))
       (HasType @x3 (FStar.Injection.op_At_Tilde_Greater uu___149 uu___150 @x0 @x1))
       (HasType @x4 (FStar.Injection.op_At_Tilde_Greater uu___150 uu___151 @x1 @x2)))
      ;; def=FStar.Injection.fsti(75,2-76,16); use=FStar.Injection.fsti(75,2-76,16)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x0)
          (HasType @x6 @x0)
          (HasType
           @x7
           (Tm_refine_728ca464818929cac990dc95cc225f9a
            uu___151
            uu___149
            uu___150
            @x0
            @x1
            @x2
            @x4
            @x3
            @x5
            @x6)))
         ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(76,11-76,15)
         (or
          label_1
          ;; def=FStar.Injection.fsti(21,39-21,45); use=FStar.Injection.fsti(76,11-76,15)
          (= @x5 @x6)))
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

; QUERY ID: (FStar.Injection.inj_comp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.Injection.Mkcinj (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.Injection.Mkcinj_@0 (Term) Universe)
; Projector
(declare-fun FStar.Injection.Mkcinj_@1 (Term) Universe)
; Projector
(declare-fun FStar.Injection.Mkcinj_@a (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkcinj_@b (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkcinj_@cf (Term) Term)
; Projector
(declare-fun FStar.Injection.Mkcinj_@inj (Term) Term)
(declare-fun FStar.Injection.__proj__Mkcinj__item__cf (Universe Universe Term Term Term) Term)
(declare-fun FStar.Injection.__proj__Mkcinj__item__inj (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Injection.cinj (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Injection.cinj@tok (Universe Universe) Term)
(declare-fun FStar.Injection.inj_comp (Universe Universe Universe Term Term Term Term Term) Term)
(declare-fun FStar.Injection.o (Universe Universe Universe Term Term Term Term Term) Term)
(declare-fun FStar.Injection.o@tok (Universe Universe Universe) Term)
(declare-fun FStar.Injection.op_At_Tilde_Greater_Greater (Universe Universe Term Term) Term)
(declare-fun
 Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7
 (Term Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun Tm_abs_5a3faa86d9217d131d7445e3120e3d25 (Term Term Universe Universe Term Term) Term)
; g: (_: b -> c) -> f: (_: a -> b) -> _: a -> c
(declare-fun Tm_arrow_2830818cab9e873cd84b88a64a90b903 (Universe Universe Universe) Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; x: 'a -> y: 'a -> _: squash (oo i2.f i1.f x == oo i2.f i1.f y) -> squash (x == y)
(declare-fun
 Tm_arrow_f5700124ab57f0790c40aa67de02a345
 (Term Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_refine_728ca464818929cac990dc95cc225f9a
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c (Universe Universe Term Term Term) Term)
(declare-fun Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 (Universe Universe Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Injection.Mkcinj ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 296)
  (=
   __@x0
   (FStar.Injection.Mkcinj
    (FStar.Injection.Mkcinj_@0 __@x0)
    (FStar.Injection.Mkcinj_@1 __@x0)
    (FStar.Injection.Mkcinj_@a __@x0)
    (FStar.Injection.Mkcinj_@b __@x0)
    (FStar.Injection.Mkcinj_@inj __@x0)
    (FStar.Injection.Mkcinj_@cf __@x0)))))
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
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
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
     (FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
      @x7))
    :pattern ((FStar.Injection.oo @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_2da70b3e1f646ac650917043c873255e))
  :named @kick_partial_app_2da70b3e1f646ac650917043c873255e))
; interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,7-12,14); use=FStar.Injection.fsti(12,20-12,47)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2830818cab9e873cd84b88a64a90b903 @u1 @u2 @u3))
     (and
      ;; def=FStar.Injection.fsti(12,7-12,14); use=FStar.Injection.fsti(12,20-12,47)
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
          (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x6 @u1 @u3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7) @x8))
        :qid FStar.Injection_interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(12,7-12,14); use=FStar.Injection.fsti(12,20-12,47)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Injection_interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903.2))
      ;; def=FStar.Injection.fsti(12,7-12,14); use=FStar.Injection.fsti(12,20-12,47)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903.3))
      ;; def=FStar.Injection.fsti(12,7-12,14); use=FStar.Injection.fsti(12,20-12,47)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)) (HasType @x6 (Tm_type @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Injection_interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903.4))
      ;; def=FStar.Injection.fsti(12,7-12,14); use=FStar.Injection.fsti(12,20-12,47)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type @u1))
          (HasType @x5 (Tm_type @u2))
          (HasType @x6 (Tm_type @u3))
          (HasType @x7 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x5 @x6 @u2 @u3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid FStar.Injection_interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903.5))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2830818cab9e873cd84b88a64a90b903 @u1 @u2 @u3)))
    :qid FStar.Injection_interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903))
  :named FStar.Injection_interpretation_Tm_arrow_2830818cab9e873cd84b88a64a90b903))
; interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
      (forall ((@x9 Term) (@x10 Term) (@x11 Term))
       (! (implies
         (and
          (HasType @x9 @x1)
          (HasType @x10 @x1)
          (HasType
           @x11
           (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x1 @x5 @x6 @x7 @x8 @x9 @x10)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11)
          (Tm_refine_5aa920a17995d0f61a4f940906701385 @u3 @x9 @x10)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x9) @x10) @x11))
        :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345.2))
      ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and (HasType @x9 @x1) (HasType @x10 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x9) @x10)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345.3))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x1 @u2 @u3 @u4 @x5 @x6 @x7 @x8)))
    :qid FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
  :named FStar.Injection_interpretation_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 296 (Term_constr_id (FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Injection.Mkcinj))
  :named constructor_distinct_FStar.Injection.Mkcinj))
; Constructor distinct
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 286 (Term_constr_id (FStar.Injection.cinj @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Injection.cinj @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Injection.cinj))
  :named constructor_distinct_FStar.Injection.cinj))
; data constructor typing elim
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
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
      (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.cinj @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (FStar.Injection.op_At_Tilde_Greater @u1 @u2 @x7 @x8))
      (HasTypeFuel @u0 @x6 (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u1 @u2 @x7 @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.cinj @u1 @u2 @x7 @x8)))
    :qid data_elim_FStar.Injection.Mkcinj))
  :named data_elim_FStar.Injection.Mkcinj))
; data constructor typing intro
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 (FStar.Injection.op_At_Tilde_Greater @u1 @u2 @x3 @x4))
      (HasTypeFuel @u0 @x6 (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u1 @u2 @x3 @x4 @x5)))
     (HasTypeFuel
      @u0
      (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.cinj @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.cinj @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Injection.Mkcinj@tok))
  :named data_typing_intro_FStar.Injection.Mkcinj@tok))
; Equation for FStar.Injection.inj_comp
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(73,4-73,12); use=FStar.Injection.fsti(73,4-73,12)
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
     (FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Injection.Mkinjection
      @u0
      @u2
      @x3
      @x5
      (FStar.Injection.oo
       @u0
       @u1
       @u2
       @x3
       @x4
       @x5
       (FStar.Injection.__proj__Mkinjection__item__f @u1 @u2 @x4 @x5 @x7)
       (FStar.Injection.__proj__Mkinjection__item__f @u0 @u1 @x3 @x4 @x6))
      (FStar.Tactics.Easy.easy
       @u0
       (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x3 @u2 @u0 @u1 @x4 @x5 @x7 @x6)
       (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x3 @u2 @u0 @u1 @x4 @x5 @x7 @x6))))
    :pattern ((FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Injection.inj_comp))
  :named equation_FStar.Injection.inj_comp))
; Equation for FStar.Injection.o
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,4-12,5); use=FStar.Injection.fsti(12,4-12,5)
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
     (FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x3 @x5 @u0 @u2 @x6 @x7))
    :pattern ((FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_FStar.Injection.o))
  :named equation_FStar.Injection.o))
; Equation for FStar.Injection.op_At_Tilde_Greater_Greater
;;; Fact-ids: Name FStar.Injection.op_At_Tilde_Greater_Greater; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(86,5-86,9); use=FStar.Injection.fsti(86,5-86,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Injection.op_At_Tilde_Greater_Greater @u0 @u1 @x2 @x3)
     (FStar.Injection.cinj @u0 @u1 @x2 @x3))
    :pattern ((FStar.Injection.op_At_Tilde_Greater_Greater @u0 @u1 @x2 @x3))
    :qid equation_FStar.Injection.op_At_Tilde_Greater_Greater))
  :named equation_FStar.Injection.op_At_Tilde_Greater_Greater))
; fresh token
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 287 (Term_constr_id (FStar.Injection.cinj@tok @u0 @u1)))
    :pattern ((FStar.Injection.cinj@tok @u0 @u1))
    :qid fresh_token_FStar.Injection.cinj@tok))
  :named fresh_token_FStar.Injection.cinj@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Injection.cinj @u2 @u3 @x4 @x5))
     (and
      (is-FStar.Injection.Mkcinj @x1)
      (= @u2 (FStar.Injection.Mkcinj_@0 @x1))
      (= @u3 (FStar.Injection.Mkcinj_@1 @x1))
      (= @x4 (FStar.Injection.Mkcinj_@a @x1))
      (= @x5 (FStar.Injection.Mkcinj_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Injection.cinj @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Injection.cinj))
  :named fuel_guarded_inversion_FStar.Injection.cinj))
; function token typing
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,4-12,5); use=FStar.Injection.fsti(12,4-12,5)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (FStar.Injection.o@tok @u0 @u1 @u2)
     (Tm_arrow_2830818cab9e873cd84b88a64a90b903 @u0 @u1 @u2))
    :pattern ((FStar.Injection.o@tok @u0 @u1 @u2))
    :qid function_token_typing_FStar.Injection.o))
  :named function_token_typing_FStar.Injection.o))
; haseq for Tm_refine_728ca464818929cac990dc95cc225f9a
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid haseqTm_refine_728ca464818929cac990dc95cc225f9a))
  :named haseqTm_refine_728ca464818929cac990dc95cc225f9a))
; haseq for Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,6-83,48); use=FStar.Injection.fsti(83,6-83,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c))
  :named haseqTm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c))
; haseq for Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,6-83,48); use=FStar.Injection.fsti(83,6-83,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u0 @u1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq (U_max @u0 @u1) (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u1) (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c5bbfbffdfb34374f0065d0caf9c1d83))
  :named haseqTm_refine_c5bbfbffdfb34374f0065d0caf9c1d83))
; interpretation_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x3 @u4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
       @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x3 @u4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
        @x1)
       @x2))
    :qid interpretation_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
  :named interpretation_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
; interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,73-12,80); use=FStar.Injection.fsti(12,73-12,80)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x1 @x2 @u3 @u4 @x5 @x6) @x0)
     (ApplyTT @x5 (ApplyTT @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x1 @x2 @u3 @u4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
  :named interpretation_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! (and
   ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Injection.cinj@tok @u0 @u1))
     :pattern ((FStar.Injection.cinj@tok @u0 @u1))
     :qid kinding_FStar.Injection.cinj@tok))
   ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Injection.cinj@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Injection.cinj@tok @u0 @u1) @x2))
     :qid kinding_FStar.Injection.cinj@tok.1))
   ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Injection.cinj @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Injection.cinj @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Injection.cinj@tok.2)))
  :named kinding_FStar.Injection.cinj@tok))
; kinding_Tm_arrow_2830818cab9e873cd84b88a64a90b903
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,7-12,14); use=FStar.Injection.fsti(12,20-12,47)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (HasType
     (Tm_arrow_2830818cab9e873cd84b88a64a90b903 @u0 @u1 @u2)
     (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_2830818cab9e873cd84b88a64a90b903 @u0 @u1 @u2)
       (Tm_type (U_max (U_max (U_succ @u2) (U_succ @u0)) (U_succ @u1)))))
    :qid kinding_Tm_arrow_2830818cab9e873cd84b88a64a90b903))
  :named kinding_Tm_arrow_2830818cab9e873cd84b88a64a90b903))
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
; kinding_Tm_arrow_f5700124ab57f0790c40aa67de02a345
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-73,21); use=FStar.Injection.fsti(73,50-76,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_type @u2))
    :pattern
     ((HasType
       (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
       (Tm_type @u2)))
    :qid kinding_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
  :named kinding_Tm_arrow_f5700124ab57f0790c40aa67de02a345))
; Projector equation
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,2-83,4); use=FStar.Injection.fsti(83,2-83,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4)
     (FStar.Injection.Mkcinj_@cf @x4))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Injection.Mkcinj_@cf))
  :named proj_equation_FStar.Injection.Mkcinj_@cf))
; Projector equation
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__inj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(82,2-82,5); use=FStar.Injection.fsti(82,2-82,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkcinj__item__inj @u0 @u1 @x2 @x3 @x4)
     (FStar.Injection.Mkcinj_@inj @x4))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__inj @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Injection.Mkcinj_@inj))
  :named proj_equation_FStar.Injection.Mkcinj_@inj))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkcinj_@0 (FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkcinj_@0))
  :named projection_inverse_FStar.Injection.Mkcinj_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkcinj_@1 (FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkcinj_@1))
  :named projection_inverse_FStar.Injection.Mkcinj_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkcinj_@a (FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkcinj_@a))
  :named projection_inverse_FStar.Injection.Mkcinj_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkcinj_@b (FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkcinj_@b))
  :named projection_inverse_FStar.Injection.Mkcinj_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkcinj_@cf (FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkcinj_@cf))
  :named projection_inverse_FStar.Injection.Mkcinj_@cf))
; Projection inverse
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.Injection.Mkcinj_@inj (FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((FStar.Injection.Mkcinj @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Injection.Mkcinj_@inj))
  :named projection_inverse_FStar.Injection.Mkcinj_@inj))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
      (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u3 @u4 @u2) @x5) @x6) @x7)
          (FStar.Injection.__proj__Mkinjection__item__f @u4 @u2 @x6 @x7 @x8))
         (FStar.Injection.__proj__Mkinjection__item__f @u3 @u4 @x5 @x6 @x9))
        @x10)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.oo@tok @u3 @u4 @u2) @x5) @x6) @x7)
          (FStar.Injection.__proj__Mkinjection__item__f @u4 @u2 @x6 @x7 @x8))
         (FStar.Injection.__proj__Mkinjection__item__f @u3 @u4 @x5 @x6 @x9))
        @x11))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid refinement_interpretation_Tm_refine_728ca464818929cac990dc95cc225f9a))
  :named refinement_interpretation_Tm_refine_728ca464818929cac990dc95cc225f9a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,6-83,48); use=FStar.Injection.fsti(83,6-83,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u2 @u3))
      ;; def=FStar.Injection.fsti(83,21-83,46); use=FStar.Injection.fsti(83,21-83,46)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(83,31-83,46)
         (=
          (ApplyTT @x1 @x7)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u3) @x4) @x5)
            (FStar.Injection.__proj__Mkcinj__item__inj @u2 @u3 @x4 @x5 @x6))
           @x7)))
        :qid refinement_interpretation_Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c))
  :named refinement_interpretation_Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,6-83,48); use=FStar.Injection.fsti(83,6-83,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x4 @x5 @u2 @u3))
      ;; def=FStar.Injection.fsti(83,21-83,46); use=FStar.Injection.fsti(83,21-83,46)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x4)
         ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(83,31-83,46)
         (=
          (ApplyTT @x1 @x7)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u3) @x4) @x5)
            @x6)
           @x7)))
        :qid refinement_interpretation_Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83))
  :named refinement_interpretation_Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(75,2-76,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_728ca464818929cac990dc95cc225f9a @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_728ca464818929cac990dc95cc225f9a))
  :named refinement_kinding_Tm_refine_728ca464818929cac990dc95cc225f9a))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,6-83,48); use=FStar.Injection.fsti(83,6-83,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c))
  :named refinement_kinding_Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,6-83,48); use=FStar.Injection.fsti(83,6-83,48)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u0 @u1 @x2 @x3 @x4)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83 @u0 @u1 @x2 @x3 @x4)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83))
  :named refinement_kinding_Tm_refine_c5bbfbffdfb34374f0065d0caf9c1d83))
; subterm ordering
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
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
      (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)
      (FStar.Injection.cinj @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Injection.Mkcinj @u1 @u2 @x3 @x4 @x5 @x6)
       (FStar.Injection.cinj @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_FStar.Injection.Mkcinj))
  :named subterm_ordering_FStar.Injection.Mkcinj))
; name-token correspondence
;;; Fact-ids: Name FStar.Injection.cinj; Namespace FStar.Injection; Name FStar.Injection.Mkcinj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-81,14); use=FStar.Injection.fsti(81,10-81,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Injection.cinj@tok @u0 @u1) @x2) @x3)
     (FStar.Injection.cinj @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Injection.cinj@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Injection.cinj @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Injection.cinj@tok))
  :named token_correspondence_FStar.Injection.cinj@tok))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,4-12,5); use=FStar.Injection.fsti(12,4-12,5)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=FStar.Injection.fsti(12,4-12,5); use=FStar.Injection.fsti(12,4-12,5)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.o@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
        @x7)
       (FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.o@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
         @x7))
      :pattern ((FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.Injection.o.1))
    :pattern ((FStar.Injection.o@tok @u0 @u1 @u2))
    :qid token_correspondence_FStar.Injection.o))
  :named token_correspondence_FStar.Injection.o))
; free var typing
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,2-83,4); use=FStar.Injection.fsti(83,2-83,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.cinj @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4)
      (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.__proj__Mkcinj__item__cf))
  :named typing_FStar.Injection.__proj__Mkcinj__item__cf))
; free var typing
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__inj; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(82,2-82,5); use=FStar.Injection.fsti(82,2-82,5)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Injection.cinj @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Injection.__proj__Mkcinj__item__inj @u0 @u1 @x2 @x3 @x4)
      (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__inj @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Injection.__proj__Mkcinj__item__inj))
  :named typing_FStar.Injection.__proj__Mkcinj__item__inj))
; free var typing
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(73,4-73,12); use=FStar.Injection.fsti(73,4-73,12)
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
      (HasType @x6 (FStar.Injection.op_At_Tilde_Greater @u0 @u1 @x3 @x4))
      (HasType @x7 (FStar.Injection.op_At_Tilde_Greater @u1 @u2 @x4 @x5)))
     (HasType
      (FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Injection.op_At_Tilde_Greater @u0 @u2 @x3 @x5)))
    :pattern ((FStar.Injection.inj_comp @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Injection.inj_comp))
  :named typing_FStar.Injection.inj_comp))
; free var typing
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,4-12,5); use=FStar.Injection.fsti(12,4-12,5)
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
      (FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x5 @u0 @u2)))
    :pattern ((FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.Injection.o))
  :named typing_FStar.Injection.o))
; free var typing
;;; Fact-ids: Name FStar.Injection.op_At_Tilde_Greater_Greater; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(86,5-86,9); use=FStar.Injection.fsti(86,5-86,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType
      (FStar.Injection.op_At_Tilde_Greater_Greater @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((FStar.Injection.op_At_Tilde_Greater_Greater @u0 @u1 @x2 @x3))
    :qid typing_FStar.Injection.op_At_Tilde_Greater_Greater))
  :named typing_FStar.Injection.op_At_Tilde_Greater_Greater))
; typing_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7
;;; Fact-ids: Name FStar.Injection.inj_comp; Namespace FStar.Injection
(assert
 (! (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7)
     (Tm_arrow_f5700124ab57f0790c40aa67de02a345 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :pattern ((Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7 @x0 @u1 @u2 @u3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
  :named typing_Tm_abs_253f13e7bad5bf5f8aa1e37aebe225e7))
; typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25
;;; Fact-ids: Name FStar.Injection.o; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(12,73-12,80); use=FStar.Injection.fsti(12,73-12,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x0 @x1 @u2 @u3 @x4 @x5)
     (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_5a3faa86d9217d131d7445e3120e3d25 @x0 @x1 @u2 @u3 @x4 @x5))
    :qid typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
  :named typing_Tm_abs_5a3faa86d9217d131d7445e3120e3d25))
(push) ;; push{1
; universe local constant
(declare-fun uu___120 () Universe)
; universe local constant
(declare-fun uu___121 () Universe)
; universe local constant
(declare-fun uu___122 () Universe)
(declare-fun label_1 () Bool)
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
     (FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.o@tok @u0 @u1 @u2) @x3) @x4) @x5) @x6)
      @x7))
    :pattern ((FStar.Injection.o @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_ed846efdbab5a9fcd83ab4f2d570f25d))
  :named @kick_partial_app_ed846efdbab5a9fcd83ab4f2d570f25d))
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
    :qid @kick_partial_app_bf4ffebd8edc35d90e915d74ee8c9519))
  :named @kick_partial_app_bf4ffebd8edc35d90e915d74ee8c9519))
; Encoding query formula : forall (a: Type) (b: Type) (c: Type) (ab: a @~>> b) (bc: b @~>> c).
;   (* - Could not prove post-condition *)
;   forall (x: a). FStar.Injection.o bc.cf ab.cf x == (FStar.Injection.inj_comp ab.inj bc.inj).f x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cinj_comp’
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
       (HasType @x0 (Tm_type uu___120))
       (HasType @x1 (Tm_type uu___121))
       (HasType @x2 (Tm_type uu___122))
       (HasType @x3 (FStar.Injection.op_At_Tilde_Greater_Greater uu___120 uu___121 @x0 @x1))
       (HasType @x4 (FStar.Injection.op_At_Tilde_Greater_Greater uu___121 uu___122 @x1 @x2)))
      ;; def=FStar.Injection.fsti(83,21-83,46); use=FStar.Injection.fsti(92,7-92,22)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x0)
         ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(92,7-92,22)
         (or
          label_1
          ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(92,7-92,22)
          (=
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.Injection.o@tok uu___120 uu___121 uu___122) @x0) @x1)
               @x2)
              (FStar.Injection.__proj__Mkcinj__item__cf uu___121 uu___122 @x1 @x2 @x4))
             (FStar.Injection.__proj__Mkcinj__item__cf uu___120 uu___121 @x0 @x1 @x3))
            @x5)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok uu___120 uu___122) @x0)
              @x2)
             (FStar.Injection.inj_comp
              uu___120
              uu___121
              uu___122
              @x0
              @x1
              @x2
              (FStar.Injection.__proj__Mkcinj__item__inj uu___120 uu___121 @x0 @x1 @x3)
              (FStar.Injection.__proj__Mkcinj__item__inj uu___121 uu___122 @x1 @x2 @x4)))
            @x5))))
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

; QUERY ID: (FStar.Injection.cinj_comp, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Injection.__proj__Mkcinj__item__cf@tok (Universe Universe) Term)
(declare-fun
 FStar.Injection.inj_either
 (Universe Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_0c9bdf404a2384de0cd0324ea4592492
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_298b6982762f7bcb2ad7a63379f70b09
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; x: either 'a 'b ->     y: either 'a 'b ->     _:       squash ((match x with             | FStar.Pervasives.Inl a -> Inl (i1.f a)             | FStar.Pervasives.Inr b -> Inr (i2.f b)) ==           (match y with             | FStar.Pervasives.Inl a -> Inl (i1.f a)             | FStar.Pervasives.Inr b -> Inr (i2.f b)))   -> squash (x == y)
(declare-fun
 Tm_arrow_32e054690d591fd3155d1c8bca766bb6
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; projectee: cinj a b -> cf: (_: a -> b){forall (x: a). cf x == projectee.inj.f x}
(declare-fun Tm_arrow_6cf389903bb06ab4d115bc933697c3c7 (Universe Universe) Term)
; x: either 'a 'b ->     y: either 'a 'b ->     _:       squash ((match x with             | FStar.Pervasives.Inl a -> Inl (i1.f a)             | FStar.Pervasives.Inr b -> Inr (i2.f b)) ==           (match y with             | FStar.Pervasives.Inl a -> Inl (i1.f a)             | FStar.Pervasives.Inr b -> Inr (i2.f b)))   -> squash (x == y)
(declare-fun
 Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
; _: either 'a 'b -> Prims.GTot (either 'c 'd)
(declare-fun
 Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
 (Universe Universe Term Term Universe Universe Term Term)
 Term)
(declare-fun
 Tm_refine_cde3fb1cffb1ade270b04286d23cbc98
 (Universe Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; interpretation_Tm_arrow_32e054690d591fd3155d1c8bca766bb6
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_32e054690d591fd3155d1c8bca766bb6 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType
           @x13
           (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98
            @u5
            @u6
            @u1
            @u2
            @x7
            @x8
            @x3
            @x9
            @x4
            @x10
            @x11
            @x12)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13)
          (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u1 @u2 @x11 @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13))
        :qid FStar.Injection_interpretation_Tm_arrow_32e054690d591fd3155d1c8bca766bb6.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Injection_interpretation_Tm_arrow_32e054690d591fd3155d1c8bca766bb6.2))
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT @x0 @x11) @x12))
        :qid FStar.Injection_interpretation_Tm_arrow_32e054690d591fd3155d1c8bca766bb6.3))))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_32e054690d591fd3155d1c8bca766bb6 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Injection_interpretation_Tm_arrow_32e054690d591fd3155d1c8bca766bb6))
  :named FStar.Injection_interpretation_Tm_arrow_32e054690d591fd3155d1c8bca766bb6))
; interpretation_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-83,48); use=FStar.Injection.fsti(81,10-83,48)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6cf389903bb06ab4d115bc933697c3c7 @u1 @u2))
     (and
      ;; def=FStar.Injection.fsti(81,10-83,48); use=FStar.Injection.fsti(81,10-83,48)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Injection.cinj @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)
          (Tm_refine_a55d3c3928f4d8b5a9e4c7cebbec211c @u1 @u2 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Injection_interpretation_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(81,10-83,48); use=FStar.Injection.fsti(81,10-83,48)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Injection_interpretation_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7.2))
      ;; def=FStar.Injection.fsti(81,10-83,48); use=FStar.Injection.fsti(81,10-83,48)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Injection_interpretation_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6cf389903bb06ab4d115bc933697c3c7 @u1 @u2)))
    :qid FStar.Injection_interpretation_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7))
  :named FStar.Injection_interpretation_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7))
; interpretation_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10))
     (and
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term) (@x12 Term) (@x13 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType
           @x13
           (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98
            @u5
            @u6
            @u1
            @u2
            @x7
            @x8
            @x3
            @x9
            @x4
            @x10
            @x11
            @x12)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13)
          (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u1 @x11 @x12)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x11) @x12) @x13))
        :qid FStar.Injection_interpretation_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0.1))
      (IsTotFun @x0)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term))
       (! (implies
         (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x11)))
        :pattern ((ApplyTT @x0 @x11))
        :qid FStar.Injection_interpretation_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0.2))
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (forall ((@x11 Term) (@x12 Term))
       (! (implies
         (and
          (HasType @x11 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
          (HasType @x12 (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x11) @x12)))
        :pattern ((ApplyTT (ApplyTT @x0 @x11) @x12))
        :qid FStar.Injection_interpretation_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0.3))))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)))
    :qid FStar.Injection_interpretation_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0))
  :named FStar.Injection_interpretation_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0))
; interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,18-69,30)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8))
     ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,18-69,30)
     (forall ((@x9 Term))
      (! (implies
        (HasType @x9 (FStar.Pervasives.either @u1 @u2 @x3 @x4))
        (HasType (ApplyTT @x0 @x9) (FStar.Pervasives.either @u5 @u6 @x7 @x8)))
       :pattern ((ApplyTT @x0 @x9))
       :qid FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3.1)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8)))
    :qid FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
  :named FStar.Injection_interpretation_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
; Equation for FStar.Injection.inj_either
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(67,4-67,14); use=FStar.Injection.fsti(67,4-67,14)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (FStar.Injection.inj_either @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
     (FStar.Injection.Mkinjection
      (U_max @u1 @u0)
      (U_max @u3 @u2)
      (FStar.Pervasives.either @u0 @u1 @x4 @x5)
      (FStar.Pervasives.either @u2 @u3 @x6 @x7)
      (Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u0 @u1 @x4 @x5 @u2 @u3 @x6 @x7 @x8 @x9)
      (FStar.Tactics.Easy.easy
       (U_max @u1 @u0)
       (Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0 @u0 @u1 @x4 @x5 @u3 @u2 @x6 @x7 @x8 @x9)
       (Tm_abs_0c9bdf404a2384de0cd0324ea4592492 @u0 @u1 @x4 @x5 @u3 @u2 @x6 @x7 @x8 @x9))))
    :pattern ((FStar.Injection.inj_either @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid equation_FStar.Injection.inj_either))
  :named equation_FStar.Injection.inj_either))
; function token typing
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,2-83,4); use=FStar.Injection.fsti(83,2-83,4)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Injection.__proj__Mkcinj__item__cf@tok @u0 @u1)
     (Tm_arrow_6cf389903bb06ab4d115bc933697c3c7 @u0 @u1))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__cf@tok @u0 @u1))
    :qid function_token_typing_FStar.Injection.__proj__Mkcinj__item__cf))
  :named function_token_typing_FStar.Injection.__proj__Mkcinj__item__cf))
; haseq for Tm_refine_cde3fb1cffb1ade270b04286d23cbc98
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98
         @u0
         @u1
         @u2
         @u3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11))))
    :qid haseqTm_refine_cde3fb1cffb1ade270b04286d23cbc98))
  :named haseqTm_refine_cde3fb1cffb1ade270b04286d23cbc98))
; interpretation_Tm_abs_0c9bdf404a2384de0cd0324ea4592492
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe)
     (@u8 Universe)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (Tm_abs_0c9bdf404a2384de0cd0324ea4592492 @u3 @u4 @x5 @x6 @u7 @u8 @x9 @x10 @x11 @x12)
        @x0)
       @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (Tm_abs_0c9bdf404a2384de0cd0324ea4592492 @u3 @u4 @x5 @x6 @u7 @u8 @x9 @x10 @x11 @x12)
         @x0)
        @x1)
       @x2))
    :qid interpretation_Tm_abs_0c9bdf404a2384de0cd0324ea4592492))
  :named interpretation_Tm_abs_0c9bdf404a2384de0cd0324ea4592492))
; interpretation_Tm_abs_298b6982762f7bcb2ad7a63379f70b09
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(69,6-69,64); use=FStar.Injection.fsti(69,6-69,64)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10) @x0)
     (let ((@lb11 @x0))
      (ite
       (is-FStar.Pervasives.Inl @lb11)
       (FStar.Pervasives.Inl
        @u5
        @u6
        @x7
        @x8
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u1 @u5) @x3) @x7)
          @x9)
         (FStar.Pervasives.Inl_@v @lb11)))
       (ite
        (is-FStar.Pervasives.Inr @lb11)
        (FStar.Pervasives.Inr
         @u5
         @u6
         @x7
         @x8
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u2 @u6) @x4) @x8)
           @x10)
          (FStar.Pervasives.Inr_@v @lb11)))
        Tm_unit))))
    :pattern
     ((ApplyTT
       (Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u1 @u2 @x3 @x4 @u5 @u6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
  :named interpretation_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
; kinding_Tm_arrow_32e054690d591fd3155d1c8bca766bb6
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_32e054690d591fd3155d1c8bca766bb6 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_32e054690d591fd3155d1c8bca766bb6 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_32e054690d591fd3155d1c8bca766bb6))
  :named kinding_Tm_arrow_32e054690d591fd3155d1c8bca766bb6))
; kinding_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(81,10-83,48); use=FStar.Injection.fsti(81,10-83,48)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_6cf389903bb06ab4d115bc933697c3c7 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_6cf389903bb06ab4d115bc933697c3c7 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7))
  :named kinding_Tm_arrow_6cf389903bb06ab4d115bc933697c3c7))
; kinding_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType
       (Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
       (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0))
  :named kinding_Tm_arrow_bc0ff0b366d199d2805e05aa47186bf0))
; kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Pervasives.fsti(585,18-585,28); use=FStar.Injection.fsti(69,18-69,30)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term))
   (! (HasType
     (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
     (Tm_type (U_max (U_max (U_max @u5 @u0) @u1) @u4)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7)
       (Tm_type (U_max (U_max (U_max @u5 @u0) @u1) @u4))))
    :qid kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
  :named kinding_Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3))
; refinement_interpretation
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98
       @u2
       @u3
       @u4
       @u5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
      (=
       (let ((@lb14 @x12))
        (ite
         (is-FStar.Pervasives.Inl @lb14)
         (FStar.Pervasives.Inl
          @u3
          @u2
          @x6
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u4 @u3) @x8) @x6)
            @x9)
           (FStar.Pervasives.Inl_@v @lb14)))
         (ite
          (is-FStar.Pervasives.Inr @lb14)
          (FStar.Pervasives.Inr
           @u3
           @u2
           @x6
           @x7
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u5 @u2) @x10) @x7)
             @x11)
            (FStar.Pervasives.Inr_@v @lb14)))
          Tm_unit)))
       (let ((@lb14 @x13))
        (ite
         (is-FStar.Pervasives.Inl @lb14)
         (FStar.Pervasives.Inl
          @u3
          @u2
          @x6
          @x7
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u4 @u3) @x8) @x6)
            @x9)
           (FStar.Pervasives.Inl_@v @lb14)))
         (ite
          (is-FStar.Pervasives.Inr @lb14)
          (FStar.Pervasives.Inr
           @u3
           @u2
           @x6
           @x7
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkinjection__item__f@tok @u5 @u2) @x10) @x7)
             @x11)
            (FStar.Pervasives.Inr_@v @lb14)))
          Tm_unit))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98
        @u2
        @u3
        @u4
        @u5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13)))
    :qid refinement_interpretation_Tm_refine_cde3fb1cffb1ade270b04286d23cbc98))
  :named refinement_interpretation_Tm_refine_cde3fb1cffb1ade270b04286d23cbc98))
; refinement kinding
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(21,25-21,35); use=FStar.Injection.fsti(69,2-70,16)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (HasType
     (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_cde3fb1cffb1ade270b04286d23cbc98 @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cde3fb1cffb1ade270b04286d23cbc98))
  :named refinement_kinding_Tm_refine_cde3fb1cffb1ade270b04286d23cbc98))
; Name-token correspondence
;;; Fact-ids: Name FStar.Injection.__proj__Mkcinj__item__cf; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(83,2-83,4); use=FStar.Injection.fsti(83,2-83,4)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Injection.fsti(83,2-83,4); use=FStar.Injection.fsti(83,2-83,4)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkcinj__item__cf@tok @u0 @u1) @x2) @x3)
        @x4)
       (FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkcinj__item__cf@tok @u0 @u1) @x2) @x3)
         @x4))
      :pattern ((FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Injection.__proj__Mkcinj__item__cf.1))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__cf@tok @u0 @u1))
    :qid token_correspondence_FStar.Injection.__proj__Mkcinj__item__cf))
  :named token_correspondence_FStar.Injection.__proj__Mkcinj__item__cf))
; free var typing
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(67,4-67,14); use=FStar.Injection.fsti(67,4-67,14)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasType @x4 (Tm_type @u0))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (Tm_type @u2))
      (HasType @x7 (Tm_type @u3))
      (HasType @x8 (FStar.Injection.op_At_Tilde_Greater @u0 @u2 @x4 @x6))
      (HasType @x9 (FStar.Injection.op_At_Tilde_Greater @u1 @u3 @x5 @x7)))
     (HasType
      (FStar.Injection.inj_either @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Injection.op_At_Tilde_Greater
       (U_max @u1 @u0)
       (U_max @u3 @u2)
       (FStar.Pervasives.either @u0 @u1 @x4 @x5)
       (FStar.Pervasives.either @u2 @u3 @x6 @x7))))
    :pattern ((FStar.Injection.inj_either @u0 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_FStar.Injection.inj_either))
  :named typing_FStar.Injection.inj_either))
; typing_Tm_abs_0c9bdf404a2384de0cd0324ea4592492
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_0c9bdf404a2384de0cd0324ea4592492 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_arrow_32e054690d591fd3155d1c8bca766bb6 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :pattern ((Tm_abs_0c9bdf404a2384de0cd0324ea4592492 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_0c9bdf404a2384de0cd0324ea4592492))
  :named typing_Tm_abs_0c9bdf404a2384de0cd0324ea4592492))
; typing_Tm_abs_298b6982762f7bcb2ad7a63379f70b09
;;; Fact-ids: Name FStar.Injection.inj_either; Namespace FStar.Injection
(assert
 (! ;; def=FStar.Injection.fsti(69,6-69,64); use=FStar.Injection.fsti(69,6-69,64)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@u4 Universe)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9)
     (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7))
    :pattern ((Tm_abs_298b6982762f7bcb2ad7a63379f70b09 @u0 @u1 @x2 @x3 @u4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
  :named typing_Tm_abs_298b6982762f7bcb2ad7a63379f70b09))
(push) ;; push{1
; universe local constant
(declare-fun uu___232 () Universe)
; universe local constant
(declare-fun uu___233 () Universe)
; universe local constant
(declare-fun uu___234 () Universe)
; universe local constant
(declare-fun uu___235 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkcinj__item__cf@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_acb9102e53cc1d2cd7c956d608372a47))
  :named @kick_partial_app_acb9102e53cc1d2cd7c956d608372a47))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Injection.__proj__Mkcinj__item__cf@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Injection.__proj__Mkcinj__item__cf @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_2b9207ae9b9f6ebb3222d404be7c07e8))
  :named @kick_partial_app_2b9207ae9b9f6ebb3222d404be7c07e8))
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
    :qid @kick_partial_app_7e251dbfe24a264bf53c7da12d2fce8c))
  :named @kick_partial_app_7e251dbfe24a264bf53c7da12d2fce8c))
; Encoding query formula : forall ('a: Type) ('b: Type) ('c: Type) ('d: Type) (i1: 'a @~>> 'c) (i2: 'b @~>> 'd).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == FStar.Pervasives.either 'a 'b ==>
;     (forall (return_val: Type).
;         return_val == FStar.Pervasives.either 'c 'd ==>
;         (forall (return_val: FStar.Pervasives.either 'a 'b @~> FStar.Pervasives.either 'c 'd).
;             return_val == FStar.Injection.inj_either i1.inj i2.inj ==>
;             (forall (_: FStar.Pervasives.either 'a 'b).
;                 (* - Could not prove post-condition *)
;                 forall (k: Prims.pure_post (FStar.Pervasives.either 'c 'd)).
;                   (forall (x: FStar.Pervasives.either 'c 'd). {:pattern Prims.guard_free (k x)} k x) ==>
;                   ~(Inl? _) /\ ~(Inr? _) ==> Prims.l_False) /\
;             (forall (x: FStar.Pervasives.either 'a 'b).
;                 (match x with
;                   | FStar.Pervasives.Inl a -> FStar.Pervasives.Inl (i1.cf a)
;                   | FStar.Pervasives.Inr b -> FStar.Pervasives.Inr (i2.cf b)) ==
;                 (FStar.Injection.inj_either i1.inj i2.inj).f x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let cinj_either’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___232))
       (HasType @x1 (Tm_type uu___233))
       (HasType @x2 (Tm_type uu___234))
       (HasType @x3 (Tm_type uu___235))
       (HasType @x4 (FStar.Injection.op_At_Tilde_Greater_Greater uu___232 uu___234 @x0 @x2))
       (HasType @x5 (FStar.Injection.op_At_Tilde_Greater_Greater uu___233 uu___235 @x1 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(98,2-99,68)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max uu___232 uu___233)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(98,2-99,68)
          (= @x6 (FStar.Pervasives.either uu___232 uu___233 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(98,2-99,68)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___234 uu___235)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(98,2-99,68)
             (= @x7 (FStar.Pervasives.either uu___234 uu___235 @x2 @x3)))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Injection.fsti(98,2-99,68)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType
                 @x8
                 (FStar.Injection.op_At_Tilde_Greater
                  (U_max uu___232 uu___233)
                  (U_max uu___234 uu___235)
                  (FStar.Pervasives.either uu___232 uu___233 @x0 @x1)
                  (FStar.Pervasives.either uu___234 uu___235 @x2 @x3)))
                ;; def=Prims.fst(322,26-322,41); use=FStar.Injection.fsti(98,2-99,68)
                (=
                 @x8
                 (FStar.Injection.inj_either
                  uu___232
                  uu___233
                  uu___234
                  uu___235
                  @x0
                  @x1
                  @x2
                  @x3
                  (FStar.Injection.__proj__Mkcinj__item__inj uu___232 uu___234 @x0 @x2 @x4)
                  (FStar.Injection.__proj__Mkcinj__item__inj uu___233 uu___235 @x1 @x3 @x5))))
               ;; def=FStar.Injection.fsti(83,21-83,46); use=FStar.Injection.fsti(99,7-99,67)
               (and
                ;; def=FStar.Injection.fsti(98,2-99,68); use=FStar.Injection.fsti(98,2-99,68)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 (FStar.Pervasives.either uu___232 uu___233 @x0 @x1))
                   ;; def=FStar.Injection.fsti(98,2-99,68); use=FStar.Injection.fsti(98,2-99,68)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType
                        @x10
                        (Prims.pure_post
                         (U_max uu___234 uu___235)
                         (FStar.Pervasives.either uu___234 uu___235 @x2 @x3)))
                       ;; def=Prims.fst(368,29-368,90); use=FStar.Injection.fsti(99,7-99,67)
                       (forall ((@x11 Term))
                        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(99,7-99,67)
                         (Valid
                          ;; def=Prims.fst(368,86-368,89); use=FStar.Injection.fsti(99,7-99,67)
                          (ApplyTT @x10 @x11))
                         :pattern ((ApplyTT @x10 @x11))
                         :qid @query.6))
                       ;; def=FStar.Injection.fsti(99,8-99,66); use=FStar.Injection.fsti(99,8-99,66)
                       (not
                        ;; def=FStar.Injection.fsti(99,8-99,66); use=FStar.Injection.fsti(99,8-99,66)
                        (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___232 uu___233 @x0 @x1 @x9)))
                       ;; def=FStar.Injection.fsti(99,8-99,66); use=FStar.Injection.fsti(99,8-99,66)
                       (not
                        ;; def=FStar.Injection.fsti(99,8-99,66); use=FStar.Injection.fsti(99,8-99,66)
                        (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr uu___232 uu___233 @x0 @x1 @x9))))
                      label_1)
                     :qid @query.5)))
                  :qid @query.4))
                ;; def=FStar.Injection.fsti(83,21-83,46); use=FStar.Injection.fsti(99,7-99,67)
                (forall ((@x9 Term))
                 (! (implies
                   (HasType @x9 (FStar.Pervasives.either uu___232 uu___233 @x0 @x1))
                   ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(99,7-99,67)
                   (or
                    label_2
                    ;; def=FStar.Injection.fsti(83,31-83,46); use=FStar.Injection.fsti(99,7-99,67)
                    (=
                     (let ((@lb10 @x9))
                      (ite
                       (is-FStar.Pervasives.Inl @lb10)
                       (FStar.Pervasives.Inl
                        uu___234
                        uu___235
                        @x2
                        @x3
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Injection.__proj__Mkcinj__item__cf@tok uu___232 uu___234)
                            @x0)
                           @x2)
                          @x4)
                         (FStar.Pervasives.Inl_@v @lb10)))
                       (ite
                        (is-FStar.Pervasives.Inr @lb10)
                        (FStar.Pervasives.Inr
                         uu___234
                         uu___235
                         @x2
                         @x3
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.Injection.__proj__Mkcinj__item__cf@tok uu___233 uu___235)
                             @x1)
                            @x3)
                           @x5)
                          (FStar.Pervasives.Inr_@v @lb10)))
                        Tm_unit)))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.Injection.__proj__Mkinjection__item__f@tok
                          (U_max uu___232 uu___233)
                          (U_max uu___234 uu___235))
                         (FStar.Pervasives.either uu___232 uu___233 @x0 @x1))
                        (FStar.Pervasives.either uu___234 uu___235 @x2 @x3))
                       (FStar.Injection.inj_either
                        uu___232
                        uu___233
                        uu___234
                        uu___235
                        @x0
                        @x1
                        @x2
                        @x3
                        (FStar.Injection.__proj__Mkcinj__item__inj uu___232 uu___234 @x0 @x2 @x4)
                        (FStar.Injection.__proj__Mkcinj__item__inj uu___233 uu___235 @x1 @x3 @x5)))
                      @x9))))
                  :qid @query.7))))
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

; QUERY ID: (FStar.Injection.cinj_either, 1)
; STATUS: unsat
