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

(declare-fun FStar.GhostSet.as_set_ (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.GhostSet.as_set_.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.GhostSet.as_set_@tok (Universe) Term)
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun FStar.GhostSet.singleton (Universe Term Term) Term)
(declare-fun FStar.GhostSet.union (Universe Term Term Term) Term)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.GhostSet.as_set (Universe Term) Term)
(declare-fun Pulse.Lib.GhostSet.as_set@tok (Universe) Term)
(declare-fun Pulse.Lib.GhostSet.is_finite (Universe Term Term) Term)
(declare-fun Tm_abs_47378d02654c2b8b0f87ebe78c951678 (Universe Term Term) Term)
; l: Prims.list a -> set a
(declare-fun Tm_arrow_17f1a914ce79969081b89bcac5b70a5b (Universe) Term)
; l: list t -> Prims.GTot prop
(declare-fun Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 (Universe Term) Term)
; l: list t -> set t
(declare-fun Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd (Universe) Term)
; l: list t -> set t
(declare-fun Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc (Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.GhostSet.as_set_ @u0 @x1 @x2)
     (FStar.GhostSet.as_set_.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
  :named @fuel_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.GhostSet.as_set_.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.GhostSet.as_set_.fuel_instrumented))
  :named @fuel_irrelevance_FStar.GhostSet.as_set_.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.GhostSet.as_set_ @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1) @x2))
    :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
    :qid @kick_partial_app_1de9a1ba22a690d530d7169790943901))
  :named @kick_partial_app_1de9a1ba22a690d530d7169790943901))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_c0bd40870201ef5a0beb2dcd9cc2e5b3))
  :named @kick_partial_app_c0bd40870201ef5a0beb2dcd9cc2e5b3))
; interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u1))
     (and
      ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.GhostSet.set @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b.1))
      (IsTotFun @x0)
      ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u1)))
    :qid FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
  :named FStar.GhostSet_interpretation_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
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
; interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,35); use=Pulse.Lib.GhostSet.fst(26,25-26,26)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2))
     (and
      ;; def=FStar.GhostSet.fsti(116,29-116,35); use=Pulse.Lib.GhostSet.fst(26,25-26,26)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Prims.list @u1 @x2)) (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u1 @x2)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named Pulse.Lib.GhostSet_interpretation_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=Pulse.Lib.GhostSet.fsti(24,12-24,23)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u1))
     (and
      ;; def=FStar.GhostSet.fsti(116,20-116,44); use=Pulse.Lib.GhostSet.fsti(24,12-24,23)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u1)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
  :named Pulse.Lib.GhostSet_interpretation_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
; interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,44); use=Pulse.Lib.GhostSet.fsti(24,16-24,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u1 @x2))
     (and
      ;; def=FStar.GhostSet.fsti(116,29-116,44); use=Pulse.Lib.GhostSet.fsti(24,16-24,23)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.list @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (FStar.GhostSet.set @u1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u1 @x2)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
  :named Pulse.Lib.GhostSet_interpretation_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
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
; Equation for Pulse.Lib.GhostSet.is_finite
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,4-26,13); use=Pulse.Lib.GhostSet.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2)
     (Prims.l_Exists @u0 (Prims.list @u0 @x1) (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
    :qid defn_equation_Pulse.Lib.GhostSet.is_finite))
  :named defn_equation_Pulse.Lib.GhostSet.is_finite))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Pulse.Lib.GhostSet.as_set
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid equation_Pulse.Lib.GhostSet.as_set))
  :named equation_Pulse.Lib.GhostSet.as_set))
; Equation for Pulse.Lib.GhostSet.is_finite
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,4-26,13); use=Pulse.Lib.GhostSet.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
     ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 (Prims.list @u0 @x1))
        ;; def=Pulse.Lib.GhostSet.fst(26,28-26,41); use=Pulse.Lib.GhostSet.fst(26,28-26,41)
        (= @x2 (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1) @x3)))
       :qid equation_Pulse.Lib.GhostSet.is_finite.1)))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostSet.is_finite))
  :named equation_Pulse.Lib.GhostSet.is_finite))
; Equation for fuel-instrumented recursive function: FStar.GhostSet.as_set'
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (FStar.GhostSet.empty @u1 @x2)
        (ite
         (is-Prims.Cons @lb4)
         (FStar.GhostSet.union
          @u1
          @x2
          (FStar.GhostSet.singleton @u1 @x2 (Prims.Cons_@hd @lb4))
          (FStar.GhostSet.as_set_.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.GhostSet.as_set_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.GhostSet.as_set_.fuel_instrumented))
  :named equation_with_fuel_FStar.GhostSet.as_set_.fuel_instrumented))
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
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.GhostSet.as_set_@tok @u0) (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u0))
    :pattern ((FStar.GhostSet.as_set_@tok @u0))
    :qid function_token_typing_FStar.GhostSet.as_set_))
  :named function_token_typing_FStar.GhostSet.as_set_))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.GhostSet.as_set@tok @u0) (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u0))
    :pattern ((Pulse.Lib.GhostSet.as_set@tok @u0))
    :qid function_token_typing_Pulse.Lib.GhostSet.as_set))
  :named function_token_typing_Pulse.Lib.GhostSet.as_set))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; interpretation_Tm_abs_47378d02654c2b8b0f87ebe78c951678
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u1 @x2 @x3) @x0)
     (Prims.eq2
      @u1
      (FStar.GhostSet.set @u1 @x2)
      @x3
      (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u1) @x2) @x0)))
    :pattern ((ApplyTT (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
  :named interpretation_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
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
; kinding_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=FStar.GhostSet.fsti(116,20-116,44)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_17f1a914ce79969081b89bcac5b70a5b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
  :named kinding_Tm_arrow_17f1a914ce79969081b89bcac5b70a5b))
; kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,35); use=Pulse.Lib.GhostSet.fst(26,25-26,26)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
  :named kinding_Tm_arrow_a1c23f05d4ee72892690ac239bf26df3))
; kinding_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,20-116,44); use=Pulse.Lib.GhostSet.fsti(24,12-24,23)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
  :named kinding_Tm_arrow_b2e6b1be92fbd779e68cf6f8e8a777dd))
; kinding_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,29-116,44); use=Pulse.Lib.GhostSet.fsti(24,16-24,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
  :named kinding_Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc))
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
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Exists @u0 (Prims.list @u0 @x1) (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2)))
     ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
     (exists ((@x3 Term))
      (! (and
        (HasType @x3 (Prims.list @u0 @x1))
        ;; def=Pulse.Lib.GhostSet.fst(26,28-26,41); use=Pulse.Lib.GhostSet.fst(26,28-26,41)
        (= @x2 (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1) @x3)))
       :qid l_quant_interp_916b7666ace6c896ad1ffddaff756f92.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        @u0
        (Prims.list @u0 @x1)
        (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2))))
    :qid l_quant_interp_916b7666ace6c896ad1ffddaff756f92))
  :named l_quant_interp_916b7666ace6c896ad1ffddaff756f92))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1) @x2)
       (FStar.GhostSet.as_set_ @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.GhostSet.as_set_@tok @u0) @x1) @x2))
      :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
      :qid token_correspondence_FStar.GhostSet.as_set_.1))
    :pattern ((FStar.GhostSet.as_set_@tok @u0))
    :qid token_correspondence_FStar.GhostSet.as_set_))
  :named token_correspondence_FStar.GhostSet.as_set_))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType
      (FStar.GhostSet.as_set_.fuel_instrumented @u0 @u1 @x2 @x3)
      (FStar.GhostSet.set @u1 @x2)))
    :pattern ((FStar.GhostSet.as_set_.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
  :named token_correspondence_FStar.GhostSet.as_set_.fuel_instrumented))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
    (forall ((@x1 Term))
     (! (= (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1) (Pulse.Lib.GhostSet.as_set @u0 @x1))
      :pattern ((ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
      :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
      :qid token_correspondence_Pulse.Lib.GhostSet.as_set.1))
    :pattern ((Pulse.Lib.GhostSet.as_set@tok @u0))
    :qid token_correspondence_Pulse.Lib.GhostSet.as_set))
  :named token_correspondence_Pulse.Lib.GhostSet.as_set))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.as_set'; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(116,8-116,15); use=FStar.GhostSet.fsti(116,8-116,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.GhostSet.as_set_ @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.as_set_ @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.as_set_))
  :named typing_FStar.GhostSet.as_set_))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(30,4-30,9); use=FStar.GhostSet.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.singleton; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(31,4-31,13); use=FStar.GhostSet.fsti(31,4-31,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.GhostSet.singleton @u0 @x1 @x2) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.singleton @u0 @x1 @x2))
    :qid typing_FStar.GhostSet.singleton))
  :named typing_FStar.GhostSet.singleton))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.union; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(32,4-32,9); use=FStar.GhostSet.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.union @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.union @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.union))
  :named typing_FStar.GhostSet.union))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.as_set; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(24,4-24,10); use=Pulse.Lib.GhostSet.fsti(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (Pulse.Lib.GhostSet.as_set @u0 @x1)
      (Tm_arrow_cdc4e75e7e37194ec78ad2c54420c8bc @u0 @x1)))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid typing_Pulse.Lib.GhostSet.as_set))
  :named typing_Pulse.Lib.GhostSet.as_set))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,4-26,13); use=Pulse.Lib.GhostSet.fst(26,4-26,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.GhostSet.set @u0 @x1)))
     (HasType (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostSet.is_finite))
  :named typing_Pulse.Lib.GhostSet.is_finite))
; typing_Tm_abs_47378d02654c2b8b0f87ebe78c951678
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(26,18-26,41); use=Pulse.Lib.GhostSet.fst(26,18-26,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2)
     (Tm_arrow_a1c23f05d4ee72892690ac239bf26df3 @u0 @x1))
    :pattern ((Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2))
    :qid typing_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
  :named typing_Tm_abs_47378d02654c2b8b0f87ebe78c951678))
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
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,22-28,48); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
  :named refinement_kinding_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,22-28,48); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.GhostSet.set @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
      (Valid
       ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
       (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
  :named refinement_interpretation_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
; haseq for Tm_refine_3c9aba3d5c5d543ec628a06908ff4972
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,22-28,48); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.GhostSet.set @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1))))
    :qid haseqTm_refine_3c9aba3d5c5d543ec628a06908ff4972))
  :named haseqTm_refine_3c9aba3d5c5d543ec628a06908ff4972))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_b0b8c162d44a8d1723ae6238219c0df7))
  :named @kick_partial_app_b0b8c162d44a8d1723ae6238219c0df7))
; Encoding query formula : forall (t: Type) (x: FStar.GhostSet.set t {Pulse.Lib.GhostSet.is_finite x}).
;   (* - Could not prove post-condition *) exists (x: Prims.list t). x == Pulse.Lib.GhostSet.as_set x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_elim’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 uu___36 @x0)))
      ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=Pulse.Lib.GhostSet.fst(29,65-29,78)
      (or
       label_1
       ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=Pulse.Lib.GhostSet.fst(29,65-29,78)
       (exists ((@x2 Term))
        (! (and
          (HasType @x2 (Prims.list uu___36 @x0))
          ;; def=Pulse.Lib.GhostSet.fst(29,65-29,78); use=Pulse.Lib.GhostSet.fst(29,65-29,78)
          (= @x1 (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___36) @x0) @x2)))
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

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_elim, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.equal (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.memP.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.memP.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.memP.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_35b815ea58722a17e3ddea4ac08858dd))
  :named @kick_partial_app_35b815ea58722a17e3ddea4ac08858dd))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.memP
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2) (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        Prims.l_False
        (ite
         (is-Prims.Cons @lb5)
         (Prims.l_or
          (Prims.eq2 @u1 @x2 @x3 (Prims.Cons_@hd @lb5))
          (FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.memP.fuel_instrumented))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Lemma: FStar.GhostSet.lemma_equal_elim
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_elim; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
      (Valid
       ;; def=FStar.GhostSet.fsti(97,14-97,27); use=FStar.GhostSet.fsti(97,14-97,27)
       (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(98,14-98,24); use=FStar.GhostSet.fsti(98,14-98,24)
     (= @x2 @x3))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_elim))
  :named lemma_FStar.GhostSet.lemma_equal_elim))
; Lemma: FStar.GhostSet.lemma_equal_intro
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_intro; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(92,15-92,46); use=FStar.GhostSet.fsti(92,15-92,46)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(92,26-92,45); use=FStar.GhostSet.fsti(92,26-92,45)
         (= (FStar.GhostSet.mem @u0 @x1 @x4 @x2) (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.lemma_equal_intro.1)))
     ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
     (Valid
      ;; def=FStar.GhostSet.fsti(93,13-93,26); use=FStar.GhostSet.fsti(93,13-93,26)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_intro))
  :named lemma_FStar.GhostSet.lemma_equal_intro))
; Lemma: FStar.GhostSet.lemma_equal_refl
;;; Fact-ids: Name FStar.GhostSet.lemma_equal_refl; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(102,14-102,24); use=FStar.GhostSet.fsti(102,14-102,24)
      (= @x2 @x3))
     ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
     (Valid
      ;; def=FStar.GhostSet.fsti(103,14-103,27); use=FStar.GhostSet.fsti(103,14-103,27)
      (FStar.GhostSet.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.lemma_equal_refl))
  :named lemma_FStar.GhostSet.lemma_equal_refl))
; Lemma: FStar.GhostSet.mem_empty
;;; Fact-ids: Name FStar.GhostSet.mem_empty; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (not (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.empty @u0 @x1)))
    :qid lemma_FStar.GhostSet.mem_empty))
  :named lemma_FStar.GhostSet.mem_empty))
; Lemma: FStar.GhostSet.mem_singleton
;;; Fact-ids: Name FStar.GhostSet.mem_singleton; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     ;; def=FStar.GhostSet.fsti(53,12-53,45); use=FStar.GhostSet.fsti(53,12-53,45)
     (iff
      ;; def=FStar.GhostSet.fsti(53,13-53,32); use=FStar.GhostSet.fsti(53,13-53,32)
      (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x3 (FStar.GhostSet.singleton @u0 @x1 @x2)))
      ;; def=FStar.GhostSet.fsti(53,38-53,44); use=FStar.GhostSet.fsti(53,38-53,44)
      (= @x2 @x3)))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x3 (FStar.GhostSet.singleton @u0 @x1 @x2)))
    :qid lemma_FStar.GhostSet.mem_singleton))
  :named lemma_FStar.GhostSet.mem_singleton))
; Lemma: FStar.GhostSet.mem_union
;;; Fact-ids: Name FStar.GhostSet.mem_union; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      (HasType @x4 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(58,12-58,58); use=FStar.GhostSet.fsti(58,12-58,58)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4))
      (Prims.op_BarBar (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (FStar.GhostSet.mem @u0 @x1 @x2 @x4))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.union @u0 @x1 @x3 @x4)))
    :qid lemma_FStar.GhostSet.mem_union))
  :named lemma_FStar.GhostSet.mem_union))
; Lemma: Pulse.Lib.GhostSet.mem_as_set'
;;; Fact-ids: Name Pulse.Lib.GhostSet.mem_as_set'; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (Prims.list @u0 @x1)))
     ;; def=Pulse.Lib.GhostSet.fsti(21,10-21,48); use=Pulse.Lib.GhostSet.fst(20,8-20,19)
     (iff
      ;; def=Pulse.Lib.GhostSet.fsti(21,11-21,28); use=Pulse.Lib.GhostSet.fst(20,8-20,19)
      (BoxBool_proj_0
       (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.as_set_.fuel_instrumented ZFuel @u0 @x1 @x3)))
      ;; def=Pulse.Lib.GhostSet.fsti(21,34-21,47); use=Pulse.Lib.GhostSet.fst(20,8-20,19)
      (Valid
       ;; def=Pulse.Lib.GhostSet.fsti(21,34-21,47); use=Pulse.Lib.GhostSet.fst(20,8-20,19)
       (FStar.List.Tot.Base.memP.fuel_instrumented ZFuel @u0 @x1 @x2 @x3))))
    :pattern
     ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.as_set_.fuel_instrumented ZFuel @u0 @x1 @x3)))
    :qid lemma_Pulse.Lib.GhostSet.mem_as_set_))
  :named lemma_Pulse.Lib.GhostSet.mem_as_set_))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 @x2) (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.List.Tot.Base.memP.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.equal; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(23,4-23,9); use=FStar.GhostSet.fsti(23,4-23,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.equal))
  :named typing_FStar.GhostSet.equal))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.mem; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(27,4-27,7); use=FStar.GhostSet.fsti(27,4-27,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.mem @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.mem))
  :named typing_FStar.GhostSet.mem))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___44 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_6bda7679b2ea04cc16f39bb010d61bca))
  :named @kick_partial_app_6bda7679b2ea04cc16f39bb010d61bca))

; Encoding query formula : forall (t: Type).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.GhostSet.is_finite FStar.GhostSet.empty ==> p pure_result) ==>
;     (forall (x: t).
;         FStar.GhostSet.mem x FStar.GhostSet.empty =
;         FStar.GhostSet.mem x (Pulse.Lib.GhostSet.as_set [])) /\
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.equal FStar.GhostSet.empty (Pulse.Lib.GhostSet.as_set []) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_empty’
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
      (HasType @x0 (Tm_type uu___44))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=Pulse.Lib.GhostSet.fsti(30,30-30,52); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
              (or
               label_2
               ;; def=Pulse.Lib.GhostSet.fsti(30,30-30,52); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
               (Valid
                ;; def=Pulse.Lib.GhostSet.fsti(30,30-30,52); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
                (Pulse.Lib.GhostSet.is_finite uu___44 @x0 (FStar.GhostSet.empty uu___44 @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
         (and
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.GhostSet.fst(32,2-32,19)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 @x0)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(32,2-32,19)
             (or
              label_3
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(32,2-32,19)
              (=
               (FStar.GhostSet.mem uu___44 @x0 @x2 (FStar.GhostSet.empty uu___44 @x0))
               (FStar.GhostSet.mem
                uu___44
                @x0
                @x2
                (ApplyTT
                 (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___44) @x0)
                 (Prims.Nil uu___44 @x0))))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.unit)
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(32,2-32,19)
              (Valid
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(32,2-32,19)
               (FStar.GhostSet.equal
                uu___44
                @x0
                (FStar.GhostSet.empty uu___44 @x0)
                (ApplyTT
                 (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___44) @x0)
                 (Prims.Nil uu___44 @x0)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(32,2-32,42)
              (ApplyTT @x1 @x2)))
            :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: Pulse.Lib.GhostSet.is_finite_empty
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_empty; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=Pulse.Lib.GhostSet.fsti(30,30-30,52); use=Pulse.Lib.GhostSet.fst(31,4-31,19)
     (Valid
      ;; def=Pulse.Lib.GhostSet.fsti(30,30-30,52); use=Pulse.Lib.GhostSet.fst(31,4-31,19)
      (Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.empty @u0 @x1))))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.empty @u0 @x1)))
    :qid lemma_Pulse.Lib.GhostSet.is_finite_empty))
  :named lemma_Pulse.Lib.GhostSet.is_finite_empty))
(push) ;; push{1
; universe local constant
(declare-fun uu___53 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_0db19300f1ef7ec6ec37cbb04130d8f7))
  :named @kick_partial_app_0db19300f1ef7ec6ec37cbb04130d8f7))

; Encoding query formula : forall (t: Type) (x: t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.singleton x) ==> p pure_result) ==>
;     (forall (x: t).
;         FStar.GhostSet.mem x (FStar.GhostSet.singleton x) =
;         FStar.GhostSet.mem x (Pulse.Lib.GhostSet.as_set [x])) /\
;     (forall (pure_result: Prims.unit).
;         FStar.GhostSet.equal (FStar.GhostSet.singleton x) (Pulse.Lib.GhostSet.as_set [x]) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_singleton’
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
      (and (HasType @x0 (Tm_type uu___53)) (HasType @x1 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=Pulse.Lib.GhostSet.fsti(31,41-31,66); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
              (or
               label_2
               ;; def=Pulse.Lib.GhostSet.fsti(31,41-31,66); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
               (Valid
                ;; def=Pulse.Lib.GhostSet.fsti(31,41-31,66); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
                (Pulse.Lib.GhostSet.is_finite uu___53 @x0 (FStar.GhostSet.singleton uu___53 @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
         (and
          ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.GhostSet.fst(35,2-35,19)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 @x0)
             ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(35,2-35,19)
             (or
              label_3
              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(35,2-35,19)
              (=
               (FStar.GhostSet.mem uu___53 @x0 @x3 (FStar.GhostSet.singleton uu___53 @x0 @x1))
               (FStar.GhostSet.mem
                uu___53
                @x0
                @x3
                (ApplyTT
                 (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___53) @x0)
                 (Prims.Cons uu___53 @x0 @x1 (Prims.Nil uu___53 @x0)))))))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(35,2-35,19)
              (Valid
               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(35,2-35,19)
               (FStar.GhostSet.equal
                uu___53
                @x0
                (FStar.GhostSet.singleton uu___53 @x0 @x1)
                (ApplyTT
                 (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___53) @x0)
                 (Prims.Cons uu___53 @x0 @x1 (Prims.Nil uu___53 @x0))))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(35,2-35,46)
              (ApplyTT @x2 @x3)))
            :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_singleton, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.memP (Universe Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.memP.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.memP.fuel_instrumented))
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
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.memP; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(228,8-228,12); use=FStar.List.Tot.Base.fst(228,8-228,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.List.Tot.Base.memP @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.memP))
  :named typing_FStar.List.Tot.Base.memP))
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
; universe local constant
(declare-fun uu___381 () Universe)
; t : Type (Type)
(declare-fun x_343b91f6a8355552a16fc3dd4c3f56ea_1 () Term)
; binder_x_343b91f6a8355552a16fc3dd4c3f56ea_1
;;; Fact-ids: 
(assert
 (! (HasType x_343b91f6a8355552a16fc3dd4c3f56ea_1 (Tm_type uu___381))
  :named binder_x_343b91f6a8355552a16fc3dd4c3f56ea_1))
; p : _: t -> Prims.prop (_: t -> Prims.prop)
(declare-fun x_4f92522dbfb3c84884ae5245bb6c690f_2 () Term)
; _: t -> prop
(declare-fun Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e (Universe) Term)
; kinding_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,22-37,35); use=Pulse.Lib.GhostSet.fst(37,28-37,35)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e))
  :named kinding_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,22-37,35); use=Pulse.Lib.GhostSet.fst(37,28-37,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e @u2)))
    :qid Pulse.Lib.GhostSet_pre_typing_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e))
  :named Pulse.Lib.GhostSet_pre_typing_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e))
; interpretation_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,22-37,35); use=Pulse.Lib.GhostSet.fst(37,28-37,35)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e @u1))
     (and
      ;; def=Pulse.Lib.GhostSet.fst(37,22-37,35); use=Pulse.Lib.GhostSet.fst(37,28-37,35)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e @u1)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e))
  :named Pulse.Lib.GhostSet_interpretation_Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e))
; binder_x_4f92522dbfb3c84884ae5245bb6c690f_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_4f92522dbfb3c84884ae5245bb6c690f_2
   (Tm_arrow_3df465b42e7bedd50aa29b3f1d6f2a1e uu___381))
  :named binder_x_4f92522dbfb3c84884ae5245bb6c690f_2))
; xs : Prims.list t (Prims.list t)
(declare-fun x_82f44da02feef122ec933aef40b7b531_3 () Term)
; binder_x_82f44da02feef122ec933aef40b7b531_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_82f44da02feef122ec933aef40b7b531_3
   (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
  :named binder_x_82f44da02feef122ec933aef40b7b531_3))

(declare-fun Tm_refine_8ea58cd64bece759240eb1cd15d946d9 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,38-45,23); use=Pulse.Lib.GhostSet.fst(37,38-45,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8ea58cd64bece759240eb1cd15d946d9))
  :named refinement_kinding_Tm_refine_8ea58cd64bece759240eb1cd15d946d9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,38-45,23); use=Pulse.Lib.GhostSet.fst(37,38-45,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
      ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
      (Valid
       ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
       (Prims.precedes
        @u2
        @u2
        (Prims.list @u2 @x3)
        (Prims.list @u2 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
        @x1
        x_82f44da02feef122ec933aef40b7b531_3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_8ea58cd64bece759240eb1cd15d946d9))
  :named refinement_interpretation_Tm_refine_8ea58cd64bece759240eb1cd15d946d9))
; haseq for Tm_refine_8ea58cd64bece759240eb1cd15d946d9
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,38-45,23); use=Pulse.Lib.GhostSet.fst(37,38-45,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u0 @x1))))
    :qid haseqTm_refine_8ea58cd64bece759240eb1cd15d946d9))
  :named haseqTm_refine_8ea58cd64bece759240eb1cd15d946d9))
(declare-fun Pulse.Lib.GhostSet.list_filterP (Universe Term Term Term) Term)


(declare-fun Tm_refine_baad1121631a9d36a30a7e29551f623e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(38,9-38,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_baad1121631a9d36a30a7e29551f623e))
  :named refinement_kinding_Tm_refine_baad1121631a9d36a30a7e29551f623e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(38,9-38,76)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(38,22-38,73)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(38,32-38,73)
         (iff
          ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(38,32-38,46)
          (Valid
           ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(38,32-38,46)
           (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x1))
          ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(38,52-38,73)
          (and
           ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(38,52-38,55)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(38,52-38,55)
            (ApplyTT @x4 @x6))
           ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(38,59-38,73)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(38,59-38,73)
            (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x5)))))
        :qid refinement_interpretation_Tm_refine_baad1121631a9d36a30a7e29551f623e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baad1121631a9d36a30a7e29551f623e))
  :named refinement_interpretation_Tm_refine_baad1121631a9d36a30a7e29551f623e))
; haseq for Tm_refine_baad1121631a9d36a30a7e29551f623e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(38,9-38,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baad1121631a9d36a30a7e29551f623e))
  :named haseqTm_refine_baad1121631a9d36a30a7e29551f623e))
; p: (_: t -> prop) -> xs: list t {xs << xs}   -> Prims.GTot     (ys: list t {forall (x: t). List.Tot.Base.memP x ys <==> p x /\ List.Tot.Base.memP x xs})
(declare-fun Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 (Universe) Term)
; kinding_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,22-45,23); use=Pulse.Lib.GhostSet.fst(37,22-45,23)
  (forall ((@u0 Universe))
   (! (HasType (Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 @u0) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935))
  :named kinding_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,22-45,23); use=Pulse.Lib.GhostSet.fst(37,22-45,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 @u2)))
    :qid Pulse.Lib.GhostSet_pre_typing_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935))
  :named Pulse.Lib.GhostSet_pre_typing_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935))
; interpretation_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,22-45,23); use=Pulse.Lib.GhostSet.fst(37,22-45,23)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 @u1))
     (and
      ;; def=Pulse.Lib.GhostSet.fst(37,22-45,23); use=Pulse.Lib.GhostSet.fst(37,22-45,23)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
          (HasType @x4 (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_refine_baad1121631a9d36a30a7e29551f623e @u1 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.GhostSet.fst(37,22-45,23); use=Pulse.Lib.GhostSet.fst(37,22-45,23)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.GhostSet_interpretation_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935.2))))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 @u1)))
    :qid Pulse.Lib.GhostSet_interpretation_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935))
  :named Pulse.Lib.GhostSet_interpretation_Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935))
(declare-fun Pulse.Lib.GhostSet.list_filterP@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.list_filterP@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.list_filterP@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.GhostSet.list_filterP.1))
    :pattern ((Pulse.Lib.GhostSet.list_filterP@tok @u0))
    :qid token_correspondence_Pulse.Lib.GhostSet.list_filterP))
  :named token_correspondence_Pulse.Lib.GhostSet.list_filterP))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.GhostSet.list_filterP@tok @u0)
     (Tm_ghost_arrow_ec6c16a388390c71af5e55d6ea75a935 @u0))
    :pattern ((Pulse.Lib.GhostSet.list_filterP@tok @u0))
    :qid function_token_typing_Pulse.Lib.GhostSet.list_filterP))
  :named function_token_typing_Pulse.Lib.GhostSet.list_filterP))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Tm_refine_8ea58cd64bece759240eb1cd15d946d9 @u0 @x1)))
     (HasType
      (Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3)
      (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3)))
    :pattern ((Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.GhostSet.list_filterP))
  :named typing_Pulse.Lib.GhostSet.list_filterP))
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 @u0) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2))
  :named refinement_kinding_Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
      ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
         ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
         (iff
          ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
          (Valid
           ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
           (FStar.List.Tot.Base.memP @u2 x_343b91f6a8355552a16fc3dd4c3f56ea_1 @x3 @x1))
          ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
          (and
           ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
            (ApplyTT x_4f92522dbfb3c84884ae5245bb6c690f_2 @x3))
           ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
            (FStar.List.Tot.Base.memP
             @u2
             x_343b91f6a8355552a16fc3dd4c3f56ea_1
             @x3
             x_82f44da02feef122ec933aef40b7b531_3)))))
        :qid refinement_interpretation_Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 @u2)))
    :qid refinement_interpretation_Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2))
  :named refinement_interpretation_Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2))
; haseq for Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 @u0)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_343b91f6a8355552a16fc3dd4c3f56ea_1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 @u0))))
    :qid haseqTm_refine_82f13f0f8b52218d20051a9d5ffc90a2))
  :named haseqTm_refine_82f13f0f8b52218d20051a9d5ffc90a2))
(declare-fun Tm_refine_814cb90d4b3d1c6941a0088262f8f04e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_814cb90d4b3d1c6941a0088262f8f04e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_814cb90d4b3d1c6941a0088262f8f04e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_814cb90d4b3d1c6941a0088262f8f04e))
  :named refinement_kinding_Tm_refine_814cb90d4b3d1c6941a0088262f8f04e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_814cb90d4b3d1c6941a0088262f8f04e @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
       (BoxBool_proj_0 @x1)
       ;; def=Pulse.Lib.GhostSet.fst(42,7-42,10); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fst(42,7-42,10); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
        (ApplyTT x_4f92522dbfb3c84884ae5245bb6c690f_2 @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_814cb90d4b3d1c6941a0088262f8f04e @x2)))
    :qid refinement_interpretation_Tm_refine_814cb90d4b3d1c6941a0088262f8f04e))
  :named refinement_interpretation_Tm_refine_814cb90d4b3d1c6941a0088262f8f04e))
; haseq for Tm_refine_814cb90d4b3d1c6941a0088262f8f04e
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_814cb90d4b3d1c6941a0088262f8f04e @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_814cb90d4b3d1c6941a0088262f8f04e @x0))))
    :qid haseqTm_refine_814cb90d4b3d1c6941a0088262f8f04e))
  :named haseqTm_refine_814cb90d4b3d1c6941a0088262f8f04e))

(declare-fun Tm_refine_95d94d437e304fcc39f80262771b0e79 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_95d94d437e304fcc39f80262771b0e79 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_95d94d437e304fcc39f80262771b0e79 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_95d94d437e304fcc39f80262771b0e79))
  :named refinement_kinding_Tm_refine_95d94d437e304fcc39f80262771b0e79))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95d94d437e304fcc39f80262771b0e79 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
      ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
         ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
         (iff
          ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
          (Valid
           ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
           (FStar.List.Tot.Base.memP @u2 x_343b91f6a8355552a16fc3dd4c3f56ea_1 @x4 @x1))
          ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
          (and
           ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
            (ApplyTT x_4f92522dbfb3c84884ae5245bb6c690f_2 @x4))
           ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
            (FStar.List.Tot.Base.memP @u2 x_343b91f6a8355552a16fc3dd4c3f56ea_1 @x4 @x3)))))
        :qid refinement_interpretation_Tm_refine_95d94d437e304fcc39f80262771b0e79.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_95d94d437e304fcc39f80262771b0e79 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_95d94d437e304fcc39f80262771b0e79))
  :named refinement_interpretation_Tm_refine_95d94d437e304fcc39f80262771b0e79))
; haseq for Tm_refine_95d94d437e304fcc39f80262771b0e79
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_95d94d437e304fcc39f80262771b0e79 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 x_343b91f6a8355552a16fc3dd4c3f56ea_1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_95d94d437e304fcc39f80262771b0e79 @u0 @x1))))
    :qid haseqTm_refine_95d94d437e304fcc39f80262771b0e79))
  :named haseqTm_refine_95d94d437e304fcc39f80262771b0e79))




; Encoding query formula : forall (k:
;   Prims.pure_post (ys:
;       Prims.list t
;         {forall (x: t). FStar.List.Tot.Base.memP x ys <==> p x /\ FStar.List.Tot.Base.memP x xs})).
;   (forall (x:
;       ys:
;       Prims.list t
;         {forall (x: t). FStar.List.Tot.Base.memP x ys <==> p x /\ FStar.List.Tot.Base.memP x xs}).
;       {:pattern Prims.guard_free (k x)}
;       k x) ==>
;   (~(Nil? xs) /\ ~(Cons? xs) ==> Prims.l_False) /\
;   (xs == [] ==>
;     (forall (x: t). FStar.List.Tot.Base.memP x [] <==> p x /\ FStar.List.Tot.Base.memP x xs)) /\
;   (~(Nil? xs) ==>
;     (forall (b: t) (b: Prims.list t).
;         xs == b :: b ==>
;         (forall (any_result: b: Prims.bool{b <==> p b})
;             (k:
;             Prims.pure_post (ys:
;                 Prims.list t
;                   { forall (x: t).
;                       FStar.List.Tot.Base.memP x ys <==> p x /\ FStar.List.Tot.Base.memP x xs })).
;             (forall (x:
;                 ys:
;                 Prims.list t
;                   { forall (x: t).
;                       FStar.List.Tot.Base.memP x ys <==> p x /\ FStar.List.Tot.Base.memP x xs }).
;                 {:pattern Prims.guard_free (k x)}
;                 k x) ==>
;             (any_result == true ==>
;               b << xs /\
;               (forall (any_result: Prims.list t).
;                   b == any_result ==>
;                   (forall (any_result:
;                       ys:
;                       Prims.list t
;                         { forall (x: t).
;                             FStar.List.Tot.Base.memP x ys <==> p x /\ FStar.List.Tot.Base.memP x b })
;                     .
;                       Pulse.Lib.GhostSet.list_filterP p b == any_result ==>
;                       (forall (return_val:
;                           ys:
;                           Prims.list t
;                             { forall (x: t).
;                                 FStar.List.Tot.Base.memP x ys <==>
;                                 p x /\ FStar.List.Tot.Base.memP x b }).
;                           return_val == Pulse.Lib.GhostSet.list_filterP p b ==>
;                           Pulse.Lib.GhostSet.list_filterP p b == return_val ==>
;                           (forall (any_result: Prims.list t).
;                               b :: Pulse.Lib.GhostSet.list_filterP p b == any_result ==>
;                               (forall (x: t).
;                                   FStar.List.Tot.Base.memP x
;                                     (b :: Pulse.Lib.GhostSet.list_filterP p b) <==>
;                                   p x /\ FStar.List.Tot.Base.memP x xs)))))) /\
;             (~(any_result = true) ==>
;               (forall (b: Prims.bool).
;                   any_result == b ==>
;                   b << xs /\
;                   (forall (any_result: Prims.list t).
;                       b == any_result ==>
;                       (forall (any_result:
;                           ys:
;                           Prims.list t
;                             { forall (x: t).
;                                 FStar.List.Tot.Base.memP x ys <==>
;                                 p x /\ FStar.List.Tot.Base.memP x b }).
;                           Pulse.Lib.GhostSet.list_filterP p b == any_result ==>
;                           (forall (x: t).
;                               FStar.List.Tot.Base.memP x (Pulse.Lib.GhostSet.list_filterP p b) <==>
;                               p x /\ FStar.List.Tot.Base.memP x b) ==>
;                           (forall (x: t).
;                               FStar.List.Tot.Base.memP x (Pulse.Lib.GhostSet.list_filterP p b) <==>
;                               p x /\ FStar.List.Tot.Base.memP x xs))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec list_filterP’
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
       (HasType @x0 (Prims.pure_post uu___381 (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 uu___381)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
      (and
       (implies
        ;; def=Pulse.Lib.GhostSet.fst(37,38-37,40); use=Pulse.Lib.GhostSet.fst(39,8-39,10)
        (and
         ;; def=Pulse.Lib.GhostSet.fst(37,38-37,40); use=Pulse.Lib.GhostSet.fst(39,8-39,10)
         (not
          ;; def=Pulse.Lib.GhostSet.fst(37,38-37,40); use=Pulse.Lib.GhostSet.fst(39,8-39,10)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___381
            x_343b91f6a8355552a16fc3dd4c3f56ea_1
            x_82f44da02feef122ec933aef40b7b531_3)))
         ;; def=Pulse.Lib.GhostSet.fst(37,38-37,40); use=Pulse.Lib.GhostSet.fst(39,8-39,10)
         (not
          ;; def=Pulse.Lib.GhostSet.fst(37,38-37,40); use=Pulse.Lib.GhostSet.fst(39,8-39,10)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___381
            x_343b91f6a8355552a16fc3dd4c3f56ea_1
            x_82f44da02feef122ec933aef40b7b531_3))))
        label_1)
       (implies
        ;; def=Pulse.Lib.GhostSet.fst(37,38-40,6); use=Pulse.Lib.GhostSet.fst(39,8-40,6)
        (=
         x_82f44da02feef122ec933aef40b7b531_3
         (Prims.Nil uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
        ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
           ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
           (or
            label_2
            ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
            (iff
             ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
             (Valid
              ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
              (FStar.List.Tot.Base.memP
               uu___381
               x_343b91f6a8355552a16fc3dd4c3f56ea_1
               @x1
               (Prims.Nil uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1)))
             ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
             (and
              ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
              (Valid
               ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
               (ApplyTT x_4f92522dbfb3c84884ae5245bb6c690f_2 @x1))
              ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
              (Valid
               ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(40,10-40,12)
               (FStar.List.Tot.Base.memP
                uu___381
                x_343b91f6a8355552a16fc3dd4c3f56ea_1
                @x1
                x_82f44da02feef122ec933aef40b7b531_3))))))
          :qid @query.2)))
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
        (not
         ;; def=Pulse.Lib.GhostSet.fst(37,38-37,40); use=Pulse.Lib.GhostSet.fst(39,8-39,10)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___381
           x_343b91f6a8355552a16fc3dd4c3f56ea_1
           x_82f44da02feef122ec933aef40b7b531_3)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
               ;; def=Pulse.Lib.GhostSet.fst(37,38-41,9); use=Pulse.Lib.GhostSet.fst(39,8-41,9)
               (=
                x_82f44da02feef122ec933aef40b7b531_3
                (Prims.Cons uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1 @x1 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 (Tm_refine_814cb90d4b3d1c6941a0088262f8f04e @x1))
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType
                      @x4
                      (Prims.pure_post
                       uu___381
                       (Tm_refine_82f13f0f8b52218d20051a9d5ffc90a2 uu___381)))
                     ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                     (forall ((@x5 Term))
                      (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                       (Valid
                        ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                        (ApplyTT @x4 @x5))
                       :pattern ((ApplyTT @x4 @x5))
                       :qid @query.7)))
                    ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                    (and
                     (implies
                      ;; def=Pulse.Lib.GhostSet.fst(42,7-42,10); use=Pulse.Lib.GhostSet.fst(42,7-42,10)
                      (= @x3 (BoxBool true))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                      (and
                       ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(43,26-43,28)
                       (or
                        label_3
                        ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(43,26-43,28)
                        (Valid
                         ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(43,26-43,28)
                         (Prims.precedes
                          uu___381
                          uu___381
                          (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
                          (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
                          @x2
                          x_82f44da02feef122ec933aef40b7b531_3)))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
                           ;; def=Pulse.Lib.GhostSet.fst(37,38-41,9); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                           (= @x2 @x5))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 (Tm_refine_95d94d437e304fcc39f80262771b0e79 uu___381 @x2))
                              ;; def=Pulse.Lib.GhostSet.fst(38,9-43,28); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                              (=
                               (Pulse.Lib.GhostSet.list_filterP
                                uu___381
                                x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                x_4f92522dbfb3c84884ae5245bb6c690f_2
                                @x2)
                               @x6))
                             ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (Tm_refine_95d94d437e304fcc39f80262771b0e79 uu___381 @x2))
                                 ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                                 (=
                                  @x7
                                  (Pulse.Lib.GhostSet.list_filterP
                                   uu___381
                                   x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                   x_4f92522dbfb3c84884ae5245bb6c690f_2
                                   @x2))
                                 ;; def=Prims.fst(578,20-578,22); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                                 (=
                                  (Pulse.Lib.GhostSet.list_filterP
                                   uu___381
                                   x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                   x_4f92522dbfb3c84884ae5245bb6c690f_2
                                   @x2)
                                  @x7))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
                                    ;; def=Pulse.Lib.GhostSet.fst(38,9-43,28); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                                    (=
                                     (Prims.Cons
                                      uu___381
                                      x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                      @x1
                                      (Pulse.Lib.GhostSet.list_filterP
                                       uu___381
                                       x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                       x_4f92522dbfb3c84884ae5245bb6c690f_2
                                       @x2))
                                     @x8))
                                   ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (HasType @x9 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
                                      ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                      (or
                                       label_4
                                       ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                       (iff
                                        ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                        (Valid
                                         ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                         (FStar.List.Tot.Base.memP
                                          uu___381
                                          x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                          @x9
                                          (Prims.Cons
                                           uu___381
                                           x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                           @x1
                                           (Pulse.Lib.GhostSet.list_filterP
                                            uu___381
                                            x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                            x_4f92522dbfb3c84884ae5245bb6c690f_2
                                            @x2))))
                                        ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                        (and
                                         ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                         (Valid
                                          ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                          (ApplyTT x_4f92522dbfb3c84884ae5245bb6c690f_2 @x9))
                                         ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                         (Valid
                                          ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(43,6-43,28)
                                          (FStar.List.Tot.Base.memP
                                           uu___381
                                           x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                           @x9
                                           x_82f44da02feef122ec933aef40b7b531_3))))))
                                     :qid @query.12)))
                                  :qid @query.11)))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8))))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                      (not
                       ;; def=Pulse.Lib.GhostSet.fst(42,7-42,10); use=Pulse.Lib.GhostSet.fst(42,7-42,10)
                       (= @x3 (BoxBool true)))
                      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.bool)
                          ;; def=Pulse.Lib.GhostSet.fst(42,7-45,23); use=Pulse.Lib.GhostSet.fst(42,7-45,23)
                          (= @x3 @x5))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                         (and
                          ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(45,21-45,23)
                          (or
                           label_5
                           ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(45,21-45,23)
                           (Valid
                            ;; def=Pulse.Lib.GhostSet.fst(39,2-45,23); use=Pulse.Lib.GhostSet.fst(45,21-45,23)
                            (Prims.precedes
                             uu___381
                             uu___381
                             (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
                             (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
                             @x2
                             x_82f44da02feef122ec933aef40b7b531_3)))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (Prims.list uu___381 x_343b91f6a8355552a16fc3dd4c3f56ea_1))
                              ;; def=Pulse.Lib.GhostSet.fst(37,38-41,9); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                              (= @x2 @x6))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (Tm_refine_95d94d437e304fcc39f80262771b0e79 uu___381 @x2))
                                 ;; def=Pulse.Lib.GhostSet.fst(38,9-45,23); use=Pulse.Lib.GhostSet.fst(39,2-45,23)
                                 (=
                                  (Pulse.Lib.GhostSet.list_filterP
                                   uu___381
                                   x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                   x_4f92522dbfb3c84884ae5245bb6c690f_2
                                   @x2)
                                  @x7)
                                 ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (HasType @x8 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
                                    ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                    (iff
                                     ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                     (Valid
                                      ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                      (FStar.List.Tot.Base.memP
                                       uu___381
                                       x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                       @x8
                                       (Pulse.Lib.GhostSet.list_filterP
                                        uu___381
                                        x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                        x_4f92522dbfb3c84884ae5245bb6c690f_2
                                        @x2)))
                                     ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                     (and
                                      ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                      (Valid
                                       ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                       (ApplyTT x_4f92522dbfb3c84884ae5245bb6c690f_2 @x8))
                                      ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                      (Valid
                                       ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                       (FStar.List.Tot.Base.memP
                                        uu___381
                                        x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                        @x8
                                        @x2)))))
                                   :qid @query.16)))
                                ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (HasType @x8 x_343b91f6a8355552a16fc3dd4c3f56ea_1)
                                   ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                   (or
                                    label_6
                                    ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                    (iff
                                     ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                     (Valid
                                      ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                      (FStar.List.Tot.Base.memP
                                       uu___381
                                       x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                       @x8
                                       (Pulse.Lib.GhostSet.list_filterP
                                        uu___381
                                        x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                        x_4f92522dbfb3c84884ae5245bb6c690f_2
                                        @x2)))
                                     ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                     (and
                                      ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                      (Valid
                                       ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                       (ApplyTT x_4f92522dbfb3c84884ae5245bb6c690f_2 @x8))
                                      ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                      (Valid
                                       ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(45,6-45,23)
                                       (FStar.List.Tot.Base.memP
                                        uu___381
                                        x_343b91f6a8355552a16fc3dd4c3f56ea_1
                                        @x8
                                        x_82f44da02feef122ec933aef40b7b531_3))))))
                                  :qid @query.17)))
                               :qid @query.15)))
                            :qid @query.14))))
                        :qid @query.13)))))
                   :qid @query.6)))
                :qid @query.5)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.GhostSet.list_filterP, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.t2b (Term) Term)
(declare-fun Pulse.Lib.GhostSet.is_finite_elim (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostSet.list_filterP (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.GhostSet.list_filterP.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Tm_refine_0a072959e7be7be61159772bf968ea07 (Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 (Universe Term) Term)
(declare-fun Tm_refine_3fc6772fd43c662650d289d5446b9daa (Universe Term Term) Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_baad1121631a9d36a30a7e29551f623e (Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3)
     (Pulse.Lib.GhostSet.list_filterP.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.GhostSet.list_filterP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (Pulse.Lib.GhostSet.list_filterP.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.GhostSet.list_filterP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.Lib.GhostSet.is_finite_elim
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(28,4-28,18); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostSet.is_finite_elim @u0 @x1 @x2)
     (FStar.IndefiniteDescription.indefinite_description_ghost
      @u0
      (Prims.list @u0 @x1)
      (Tm_abs_47378d02654c2b8b0f87ebe78c951678 @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.GhostSet.is_finite_elim @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostSet.is_finite_elim))
  :named equation_Pulse.Lib.GhostSet.is_finite_elim))
; Equation for fuel-instrumented recursive function: Pulse.Lib.GhostSet.list_filterP
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (Pulse.Lib.GhostSet.list_filterP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (Prims.Nil @u1 @x2)
        (ite
         (is-Prims.Cons @lb5)
         (let ((@lb6 (Prims.t2b (ApplyTT @x3 (Prims.Cons_@hd @lb5)))))
          (ite
           (= @lb6 (BoxBool true))
           (Prims.Cons
            @u1
            @x2
            (Prims.Cons_@hd @lb5)
            (Pulse.Lib.GhostSet.list_filterP.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5)))
           (Pulse.Lib.GhostSet.list_filterP.fuel_instrumented @u0 @u1 @x2 @x3 (Prims.Cons_@tl @lb5))))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.GhostSet.list_filterP.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
; haseq for Tm_refine_0a072959e7be7be61159772bf968ea07
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0))))
    :qid haseqTm_refine_0a072959e7be7be61159772bf968ea07))
  :named haseqTm_refine_0a072959e7be7be61159772bf968ea07))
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
; haseq for Tm_refine_3c9aba3d5c5d543ec628a06908ff4972
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,22-28,48); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.GhostSet.set @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1))))
    :qid haseqTm_refine_3c9aba3d5c5d543ec628a06908ff4972))
  :named haseqTm_refine_3c9aba3d5c5d543ec628a06908ff4972))
; haseq for Tm_refine_3fc6772fd43c662650d289d5446b9daa
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,56-28,85); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3fc6772fd43c662650d289d5446b9daa @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_3fc6772fd43c662650d289d5446b9daa @u0 @x1 @x2))))
    :qid haseqTm_refine_3fc6772fd43c662650d289d5446b9daa))
  :named haseqTm_refine_3fc6772fd43c662650d289d5446b9daa))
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
; haseq for Tm_refine_baad1121631a9d36a30a7e29551f623e
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(38,9-38,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_baad1121631a9d36a30a7e29551f623e))
  :named haseqTm_refine_baad1121631a9d36a30a7e29551f623e))
; Lemma: Pulse.Lib.GhostSet.is_finite_singleton
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_singleton; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=Pulse.Lib.GhostSet.fsti(31,41-31,66); use=Pulse.Lib.GhostSet.fst(34,4-34,23)
     (Valid
      ;; def=Pulse.Lib.GhostSet.fsti(31,41-31,66); use=Pulse.Lib.GhostSet.fst(34,4-34,23)
      (Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.singleton @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.singleton @u0 @x1 @x2)))
    :qid lemma_Pulse.Lib.GhostSet.is_finite_singleton))
  :named lemma_Pulse.Lib.GhostSet.is_finite_singleton))
; refinement_interpretation
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=Prims.fst(636,47-636,55)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=Prims.fst(636,47-636,48)
       (BoxBool_proj_0 @x1)
       ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
       (Valid
        ;; def=Prims.fst(636,21-636,22); use=Prims.fst(636,54-636,55)
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a072959e7be7be61159772bf968ea07 @x2)))
    :qid refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_interpretation_Tm_refine_0a072959e7be7be61159772bf968ea07))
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
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,22-28,48); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.GhostSet.set @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
      (Valid
       ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
       (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
  :named refinement_interpretation_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,56-28,85); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3fc6772fd43c662650d289d5446b9daa @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x4))
      ;; def=Pulse.Lib.GhostSet.fsti(28,69-28,82); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
      (= @x3 (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u2) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3fc6772fd43c662650d289d5446b9daa @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_3fc6772fd43c662650d289d5446b9daa))
  :named refinement_interpretation_Tm_refine_3fc6772fd43c662650d289d5446b9daa))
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
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(38,9-38,76)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(38,22-38,73)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(38,32-38,73)
         (iff
          ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(38,32-38,46)
          (Valid
           ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(38,32-38,46)
           (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x1))
          ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(38,52-38,73)
          (and
           ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(38,52-38,55)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,52-38,55); use=Pulse.Lib.GhostSet.fst(38,52-38,55)
            (ApplyTT @x4 @x6))
           ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(38,59-38,73)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(38,59-38,73)
            (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x5)))))
        :qid refinement_interpretation_Tm_refine_baad1121631a9d36a30a7e29551f623e.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_baad1121631a9d36a30a7e29551f623e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_baad1121631a9d36a30a7e29551f623e))
  :named refinement_interpretation_Tm_refine_baad1121631a9d36a30a7e29551f623e))
; refinement kinding
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=Prims.fst(636,37-636,58)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
  :named refinement_kinding_Tm_refine_0a072959e7be7be61159772bf968ea07))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,22-28,48); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
  :named refinement_kinding_Tm_refine_3c9aba3d5c5d543ec628a06908ff4972))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,56-28,85); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_3fc6772fd43c662650d289d5446b9daa @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3fc6772fd43c662650d289d5446b9daa @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3fc6772fd43c662650d289d5446b9daa))
  :named refinement_kinding_Tm_refine_3fc6772fd43c662650d289d5446b9daa))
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
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(38,9-38,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_baad1121631a9d36a30a7e29551f623e))
  :named refinement_kinding_Tm_refine_baad1121631a9d36a30a7e29551f623e))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (Pulse.Lib.GhostSet.list_filterP.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Tm_refine_baad1121631a9d36a30a7e29551f623e @u1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.GhostSet.list_filterP.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.GhostSet.list_filterP.fuel_instrumented))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
; free var typing
;;; Fact-ids: Name Prims.t2b; Namespace Prims
(assert
 (! ;; def=Prims.fst(636,16-636,19); use=Prims.fst(636,16-636,19)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.prop)
     (HasType (Prims.t2b @x0) (Tm_refine_0a072959e7be7be61159772bf968ea07 @x0)))
    :pattern ((Prims.t2b @x0))
    :qid typing_Prims.t2b))
  :named typing_Prims.t2b))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_elim; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(28,4-28,18); use=Pulse.Lib.GhostSet.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 @u0 @x1)))
     (HasType
      (Pulse.Lib.GhostSet.is_finite_elim @u0 @x1 @x2)
      (Tm_refine_3fc6772fd43c662650d289d5446b9daa @u0 @x2 @x1)))
    :pattern ((Pulse.Lib.GhostSet.is_finite_elim @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostSet.is_finite_elim))
  :named typing_Pulse.Lib.GhostSet.is_finite_elim))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostSet.list_filterP; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(37,8-37,20); use=Pulse.Lib.GhostSet.fst(37,8-37,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType
      (Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3)
      (Tm_refine_baad1121631a9d36a30a7e29551f623e @u0 @x1 @x2 @x3)))
    :pattern ((Pulse.Lib.GhostSet.list_filterP @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.GhostSet.list_filterP))
  :named typing_Pulse.Lib.GhostSet.list_filterP))
(push) ;; push{1
; universe local constant
(declare-fun uu___180 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_a6abc4c3e8e69db1a7e96f4c3cbb78ca))
  :named @kick_partial_app_a6abc4c3e8e69db1a7e96f4c3cbb78ca))
(declare-fun Tm_refine_b9a33aff581be42338c51bfa1114aa3e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,56-28,85); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9a33aff581be42338c51bfa1114aa3e @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b9a33aff581be42338c51bfa1114aa3e @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b9a33aff581be42338c51bfa1114aa3e))
  :named refinement_kinding_Tm_refine_b9a33aff581be42338c51bfa1114aa3e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,56-28,85); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9a33aff581be42338c51bfa1114aa3e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fsti(28,69-28,82); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
      (=
       (FStar.GhostSet.union @u2 @x3 @x4 @x5)
       (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u2) @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9a33aff581be42338c51bfa1114aa3e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9a33aff581be42338c51bfa1114aa3e))
  :named refinement_interpretation_Tm_refine_b9a33aff581be42338c51bfa1114aa3e))
; haseq for Tm_refine_b9a33aff581be42338c51bfa1114aa3e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fsti(28,56-28,85); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b9a33aff581be42338c51bfa1114aa3e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b9a33aff581be42338c51bfa1114aa3e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9a33aff581be42338c51bfa1114aa3e))
  :named haseqTm_refine_b9a33aff581be42338c51bfa1114aa3e))
(declare-fun Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
  :named refinement_kinding_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
         (iff
          ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
          (Valid
           ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
           (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x1))
          ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
          (and
           ;; def=Pulse.Lib.GhostSet.fst(51,34-51,41); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
           (BoxBool_proj_0 (FStar.GhostSet.mem @u2 @x3 @x6 @x4))
           ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
            (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x5)))))
        :qid refinement_interpretation_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
  :named refinement_interpretation_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
; haseq for Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
  :named haseqTm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))



(declare-fun Tm_abs_2c174176ca47f872122771252bf84ad1 (Term Universe Term) Term)
; typing_Tm_abs_2c174176ca47f872122771252bf84ad1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(51,34-51,41); use=Pulse.Lib.GhostSet.fst(51,34-51,41)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2c174176ca47f872122771252bf84ad1 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2c174176ca47f872122771252bf84ad1 @x0 @u1 @x2))
    :qid typing_Tm_abs_2c174176ca47f872122771252bf84ad1))
  :named typing_Tm_abs_2c174176ca47f872122771252bf84ad1))
; interpretation_Tm_abs_2c174176ca47f872122771252bf84ad1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(51,34-51,41); use=Pulse.Lib.GhostSet.fst(51,34-51,41)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2c174176ca47f872122771252bf84ad1 @x1 @u2 @x3) @x0)
     (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_2c174176ca47f872122771252bf84ad1 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2c174176ca47f872122771252bf84ad1))
  :named interpretation_Tm_abs_2c174176ca47f872122771252bf84ad1))
; Encoding query formula : forall (t: Type) (x: FStar.GhostSet.set t) (y: FStar.GhostSet.set t).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.squash (Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y))).
;     (* - Could not prove post-condition *)
;     Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y) /\
;     (forall (return_val: x: FStar.GhostSet.set t {Pulse.Lib.GhostSet.is_finite x}).
;         return_val == FStar.GhostSet.union x y ==>
;         (forall (any_result:
;             l: Prims.list t {FStar.GhostSet.union x y == Pulse.Lib.GhostSet.as_set l}).
;             Pulse.Lib.GhostSet.is_finite_elim (FStar.GhostSet.union x y) == any_result ==>
;             (forall (a: t).
;                 FStar.GhostSet.mem a (FStar.GhostSet.union x y) <==>
;                 FStar.List.Tot.Base.memP a any_result) /\
;             (forall (pure_result: Prims.unit).
;                 (forall (a: t).
;                     FStar.GhostSet.mem a (FStar.GhostSet.union x y) <==>
;                     FStar.List.Tot.Base.memP a any_result) ==>
;                 (forall (any_result:
;                     ys:
;                     Prims.list t
;                       { forall (x: t).
;                           FStar.List.Tot.Base.memP x ys <==>
;                           FStar.GhostSet.mem x x /\ FStar.List.Tot.Base.memP x any_result }).
;                     Pulse.Lib.GhostSet.list_filterP (fun a -> FStar.GhostSet.mem a x) any_result ==
;                     any_result ==>
;                     (forall (x: t).
;                         FStar.GhostSet.mem x x =
;                         FStar.GhostSet.mem x (Pulse.Lib.GhostSet.as_set any_result)) /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.GhostSet.equal x (Pulse.Lib.GhostSet.as_set any_result) ==>
;                         Pulse.Lib.GhostSet.is_finite x)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_union_r’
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
       (HasType @x0 (Tm_type uu___180))
       (HasType @x1 (FStar.GhostSet.set uu___180 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___180 @x0)))
      ;; def=Pulse.Lib.GhostSet.fst(48,2-52,33); use=Pulse.Lib.GhostSet.fst(48,2-52,33)
      (forall ((@x3 Term))
       (! (implies
         (HasType
          @x3
          (Prims.squash
           (Pulse.Lib.GhostSet.is_finite uu___180 @x0 (FStar.GhostSet.union uu___180 @x0 @x1 @x2))))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
         (and
          ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(49,27-49,38)
          (or
           label_1
           ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(49,27-49,38)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(49,27-49,38)
            (Pulse.Lib.GhostSet.is_finite uu___180 @x0 (FStar.GhostSet.union uu___180 @x0 @x1 @x2))))
          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_refine_3c9aba3d5c5d543ec628a06908ff4972 uu___180 @x0))
              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
              (= @x4 (FStar.GhostSet.union uu___180 @x0 @x1 @x2)))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (Tm_refine_b9a33aff581be42338c51bfa1114aa3e uu___180 @x0 @x1 @x2))
                 ;; def=Pulse.Lib.GhostSet.fst(49,6-49,38); use=Pulse.Lib.GhostSet.fst(49,6-49,38)
                 (=
                  (Pulse.Lib.GhostSet.is_finite_elim
                   uu___180
                   @x0
                   (FStar.GhostSet.union uu___180 @x0 @x1 @x2))
                  @x5))
                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                (and
                 ;; def=Pulse.Lib.GhostSet.fst(50,9-50,59); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 @x0)
                    ;; def=Pulse.Lib.GhostSet.fst(50,20-50,58); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                    (or
                     label_2
                     ;; def=Pulse.Lib.GhostSet.fst(50,20-50,58); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                     (iff
                      ;; def=Pulse.Lib.GhostSet.fst(50,20-50,37); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                      (BoxBool_proj_0
                       (FStar.GhostSet.mem
                        uu___180
                        @x0
                        @x6
                        (FStar.GhostSet.union uu___180 @x0 @x1 @x2)))
                      ;; def=Pulse.Lib.GhostSet.fst(50,43-50,58); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                      (Valid
                       ;; def=Pulse.Lib.GhostSet.fst(50,43-50,58); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                       (FStar.List.Tot.Base.memP uu___180 @x0 @x6 @x5)))))
                   :qid @query.4))
                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=Pulse.Lib.GhostSet.fst(50,9-50,59); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 @x0)
                        ;; def=Pulse.Lib.GhostSet.fst(50,20-50,58); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                        (iff
                         ;; def=Pulse.Lib.GhostSet.fst(50,20-50,37); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                         (BoxBool_proj_0
                          (FStar.GhostSet.mem
                           uu___180
                           @x0
                           @x7
                           (FStar.GhostSet.union uu___180 @x0 @x1 @x2)))
                         ;; def=Pulse.Lib.GhostSet.fst(50,43-50,58); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                         (Valid
                          ;; def=Pulse.Lib.GhostSet.fst(50,43-50,58); use=Pulse.Lib.GhostSet.fst(50,2-50,8)
                          (FStar.List.Tot.Base.memP uu___180 @x0 @x7 @x5))))
                       :qid @query.6)))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(48,57-52,33)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType
                         @x7
                         (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb uu___180 @x0 @x1 @x5))
                        ;; def=Pulse.Lib.GhostSet.fst(51,6-51,46); use=Pulse.Lib.GhostSet.fst(51,6-51,46)
                        (=
                         (Pulse.Lib.GhostSet.list_filterP
                          uu___180
                          @x0
                          (Tm_abs_2c174176ca47f872122771252bf84ad1 @x0 uu___180 @x1)
                          @x5)
                         @x7))
                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(52,2-52,19)
                       (and
                        ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.GhostSet.fst(52,2-52,19)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType @x8 @x0)
                           ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(52,2-52,19)
                           (or
                            label_3
                            ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(52,2-52,19)
                            (=
                             (FStar.GhostSet.mem uu___180 @x0 @x8 @x1)
                             (FStar.GhostSet.mem
                              uu___180
                              @x0
                              @x8
                              (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___180) @x0) @x7)))))
                          :qid @query.8))
                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(52,2-52,19)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.unit)
                            ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(52,2-52,19)
                            (Valid
                             ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(52,2-52,19)
                             (FStar.GhostSet.equal
                              uu___180
                              @x0
                              @x1
                              (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___180) @x0) @x7))))
                           ;; def=Pulse.Lib.GhostSet.fst(48,38-48,49); use=Pulse.Lib.GhostSet.fst(52,2-52,33)
                           (or
                            label_4
                            ;; def=Pulse.Lib.GhostSet.fst(48,38-48,49); use=Pulse.Lib.GhostSet.fst(52,2-52,33)
                            (Valid
                             ;; def=Pulse.Lib.GhostSet.fst(48,38-48,49); use=Pulse.Lib.GhostSet.fst(52,2-52,33)
                             (Pulse.Lib.GhostSet.is_finite uu___180 @x0 @x1))))
                          :qid @query.9))))
                      :qid @query.7)))
                   :qid @query.5))))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_union_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.append.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.append
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (Prims.Cons
          @u1
          @x2
          (Prims.Cons_@hd @lb5)
          (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
; Lemma: FStar.List.Tot.Properties.append_l_nil
;;; Fact-ids: Name FStar.List.Tot.Properties.append_l_nil; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.List.Tot.Properties.fsti(123,17-123,28)
     (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)) @x2))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :qid lemma_FStar.List.Tot.Properties.append_l_nil))
  :named lemma_FStar.List.Tot.Properties.append_l_nil))
; Lemma: FStar.List.Tot.Properties.precedes_append_cons_r
;;; Fact-ids: Name FStar.List.Tot.Properties.precedes_append_cons_r; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
     (Valid
      ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
      (Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4)))))
    :pattern
     ((Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4))))
    :qid lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
  :named lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.append))
  :named typing_FStar.List.Tot.Base.append))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.op_At))
  :named typing_FStar.List.Tot.Base.op_At))
(push) ;; push{1
; universe local constant
(declare-fun uu___160 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(55,12-55,38); use=Pulse.Lib.GhostSet.fst(55,12-55,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f))
  :named refinement_kinding_Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(55,12-55,38); use=Pulse.Lib.GhostSet.fst(55,12-55,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostSet.fst(55,12-55,23); use=Pulse.Lib.GhostSet.fst(55,12-55,23)
      (Valid
       ;; def=Pulse.Lib.GhostSet.fst(55,12-55,23); use=Pulse.Lib.GhostSet.fst(55,12-55,23)
       (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x4))
      ;; def=Pulse.Lib.GhostSet.fst(55,27-55,38); use=Pulse.Lib.GhostSet.fst(55,27-55,38)
      (Valid
       ;; def=Pulse.Lib.GhostSet.fst(55,27-55,38); use=Pulse.Lib.GhostSet.fst(55,27-55,38)
       (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f))
  :named refinement_interpretation_Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f))
; haseq for Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(55,12-55,38); use=Pulse.Lib.GhostSet.fst(55,12-55,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9fa81e088e4f6bce2fcf450cf31187f))
  :named haseqTm_refine_b9fa81e088e4f6bce2fcf450cf31187f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_964b2e1f56219ad3208f2816f889616e))
  :named @kick_partial_app_964b2e1f56219ad3208f2816f889616e))





; Encoding query formula : forall (t: Type) (x: FStar.GhostSet.set t) (y: FStar.GhostSet.set t).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.squash (Pulse.Lib.GhostSet.is_finite x /\ Pulse.Lib.GhostSet.is_finite y)).
;     (* - Could not prove post-condition *)
;     Pulse.Lib.GhostSet.is_finite x /\
;     (forall (any_result: FStar.GhostSet.set t).
;         x == any_result ==>
;         (forall (any_result: l: Prims.list t {x == Pulse.Lib.GhostSet.as_set l}).
;             Pulse.Lib.GhostSet.is_finite_elim x == any_result ==>
;             Pulse.Lib.GhostSet.is_finite y /\
;             (forall (any_result: FStar.GhostSet.set t).
;                 y == any_result ==>
;                 (forall (any_result: l: Prims.list t {y == Pulse.Lib.GhostSet.as_set l}).
;                     Pulse.Lib.GhostSet.is_finite_elim y == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         (forall (a: t).
;                             FStar.List.Tot.Base.memP a (any_result @ any_result) <==>
;                             FStar.List.Tot.Base.memP a any_result \/
;                             FStar.List.Tot.Base.memP a any_result) ==>
;                         (forall (x: t).
;                             FStar.GhostSet.mem x (FStar.GhostSet.union x y) =
;                             FStar.GhostSet.mem x
;                               (Pulse.Lib.GhostSet.as_set (any_result @ any_result))) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.GhostSet.equal (FStar.GhostSet.union x y)
;                               (Pulse.Lib.GhostSet.as_set (any_result @ any_result)) ==>
;                             Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_union_l’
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
       (HasType @x0 (Tm_type uu___160))
       (HasType @x1 (FStar.GhostSet.set uu___160 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___160 @x0)))
      ;; def=Pulse.Lib.GhostSet.fst(55,2-59,50); use=Pulse.Lib.GhostSet.fst(55,2-59,50)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_b9fa81e088e4f6bce2fcf450cf31187f uu___160 @x0 @x1 @x2))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
         (and
          ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(56,26-56,27)
          (or
           label_1
           ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(56,26-56,27)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(56,26-56,27)
            (Pulse.Lib.GhostSet.is_finite uu___160 @x0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.GhostSet.set uu___160 @x0))
              ;; def=Pulse.Lib.GhostSet.fsti(28,23-28,24); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
              (= @x1 @x4))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (Tm_refine_3fc6772fd43c662650d289d5446b9daa uu___160 @x1 @x0))
                 ;; def=Pulse.Lib.GhostSet.fst(56,6-56,27); use=Pulse.Lib.GhostSet.fst(56,6-56,27)
                 (= (Pulse.Lib.GhostSet.is_finite_elim uu___160 @x0 @x1) @x5))
                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
                (and
                 ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(57,26-57,27)
                 (or
                  label_2
                  ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(57,26-57,27)
                  (Valid
                   ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(57,26-57,27)
                   (Pulse.Lib.GhostSet.is_finite uu___160 @x0 @x2)))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.GhostSet.set uu___160 @x0))
                     ;; def=Pulse.Lib.GhostSet.fsti(28,23-28,24); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
                     (= @x2 @x6))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(55,72-59,50)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 (Tm_refine_3fc6772fd43c662650d289d5446b9daa uu___160 @x2 @x0))
                        ;; def=Pulse.Lib.GhostSet.fst(57,6-57,27); use=Pulse.Lib.GhostSet.fst(57,6-57,27)
                        (= (Pulse.Lib.GhostSet.is_finite_elim uu___160 @x0 @x2) @x7))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.unit)
                           ;; def=FStar.List.Tot.Properties.fsti(163,32-163,97); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType @x9 @x0)
                              ;; def=FStar.List.Tot.Properties.fsti(163,43-163,96); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                              (iff
                               ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                               (Valid
                                ;; def=FStar.List.Tot.Properties.fsti(163,43-163,66); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                                (FStar.List.Tot.Base.memP
                                 uu___160
                                 @x0
                                 @x9
                                 (FStar.List.Tot.Base.append uu___160 @x0 @x5 @x7)))
                               ;; def=FStar.List.Tot.Properties.fsti(163,72-163,96); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                               (or
                                ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                                (Valid
                                 ;; def=FStar.List.Tot.Properties.fsti(163,73-163,82); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                                 (FStar.List.Tot.Base.memP uu___160 @x0 @x9 @x5))
                                ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                                (Valid
                                 ;; def=FStar.List.Tot.Properties.fsti(163,86-163,95); use=Pulse.Lib.GhostSet.fst(58,7-58,25)
                                 (FStar.List.Tot.Base.memP uu___160 @x0 @x9 @x7)))))
                             :qid @query.7)))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(59,2-59,19)
                          (and
                           ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.GhostSet.fst(59,2-59,19)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType @x9 @x0)
                              ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(59,2-59,19)
                              (or
                               label_3
                               ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(59,2-59,19)
                               (=
                                (FStar.GhostSet.mem
                                 uu___160
                                 @x0
                                 @x9
                                 (FStar.GhostSet.union uu___160 @x0 @x1 @x2))
                                (FStar.GhostSet.mem
                                 uu___160
                                 @x0
                                 @x9
                                 (ApplyTT
                                  (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___160) @x0)
                                  (FStar.List.Tot.Base.op_At uu___160 @x0 @x5 @x7))))))
                             :qid @query.8))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(59,2-59,19)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.unit)
                               ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(59,2-59,19)
                               (Valid
                                ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(59,2-59,19)
                                (FStar.GhostSet.equal
                                 uu___160
                                 @x0
                                 (FStar.GhostSet.union uu___160 @x0 @x1 @x2)
                                 (ApplyTT
                                  (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___160) @x0)
                                  (FStar.List.Tot.Base.op_At uu___160 @x0 @x5 @x7)))))
                              ;; def=Pulse.Lib.GhostSet.fst(55,43-55,64); use=Pulse.Lib.GhostSet.fst(59,2-59,50)
                              (or
                               label_4
                               ;; def=Pulse.Lib.GhostSet.fst(55,43-55,64); use=Pulse.Lib.GhostSet.fst(59,2-59,50)
                               (Valid
                                ;; def=Pulse.Lib.GhostSet.fst(55,43-55,64); use=Pulse.Lib.GhostSet.fst(59,2-59,50)
                                (Pulse.Lib.GhostSet.is_finite
                                 uu___160
                                 @x0
                                 (FStar.GhostSet.union uu___160 @x0 @x1 @x2)))))
                             :qid @query.9))))
                         :qid @query.6)))
                      :qid @query.5)))
                   :qid @query.4))))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_union_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5b01dda4e1f7bece7753c4e37423699a (Universe Term Term Term) Term)
; haseq for Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_union_l; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0))
  :named haseqTm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0))
; haseq for Tm_refine_5b01dda4e1f7bece7753c4e37423699a
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_union_r; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5b01dda4e1f7bece7753c4e37423699a @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5b01dda4e1f7bece7753c4e37423699a @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5b01dda4e1f7bece7753c4e37423699a))
  :named haseqTm_refine_5b01dda4e1f7bece7753c4e37423699a))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_union_l; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
      (implies
       ;; def=Pulse.Lib.GhostSet.fst(55,12-55,38); use=FStar.Classical.Sugar.fsti(122,0-126,28)
       (and
        ;; def=Pulse.Lib.GhostSet.fst(55,12-55,23); use=FStar.Classical.Sugar.fsti(122,0-126,28)
        (Valid
         ;; def=Pulse.Lib.GhostSet.fst(55,12-55,23); use=FStar.Classical.Sugar.fsti(122,0-126,28)
         (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x4))
        ;; def=Pulse.Lib.GhostSet.fst(55,27-55,38); use=FStar.Classical.Sugar.fsti(122,0-126,28)
        (Valid
         ;; def=Pulse.Lib.GhostSet.fst(55,27-55,38); use=FStar.Classical.Sugar.fsti(122,0-126,28)
         (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x5)))
       ;; def=Pulse.Lib.GhostSet.fst(55,43-55,64); use=FStar.Classical.Sugar.fsti(122,0-126,28)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fst(55,43-55,64); use=FStar.Classical.Sugar.fsti(122,0-126,28)
        (Pulse.Lib.GhostSet.is_finite @u2 @x3 (FStar.GhostSet.union @u2 @x3 @x4 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0))
  :named refinement_interpretation_Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_union_r; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5b01dda4e1f7bece7753c4e37423699a @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
      (implies
       ;; def=Pulse.Lib.GhostSet.fst(48,12-48,33); use=FStar.Classical.Sugar.fsti(122,0-126,28)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fst(48,12-48,33); use=FStar.Classical.Sugar.fsti(122,0-126,28)
        (Pulse.Lib.GhostSet.is_finite @u2 @x3 (FStar.GhostSet.union @u2 @x3 @x4 @x5)))
       ;; def=Pulse.Lib.GhostSet.fst(48,38-48,49); use=FStar.Classical.Sugar.fsti(122,0-126,28)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fst(48,38-48,49); use=FStar.Classical.Sugar.fsti(122,0-126,28)
        (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5b01dda4e1f7bece7753c4e37423699a @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5b01dda4e1f7bece7753c4e37423699a))
  :named refinement_interpretation_Tm_refine_5b01dda4e1f7bece7753c4e37423699a))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_union_l; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0))
  :named refinement_kinding_Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_union_r; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5b01dda4e1f7bece7753c4e37423699a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5b01dda4e1f7bece7753c4e37423699a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5b01dda4e1f7bece7753c4e37423699a))
  :named refinement_kinding_Tm_refine_5b01dda4e1f7bece7753c4e37423699a))
(push) ;; push{1
; universe local constant
(declare-fun uu___78 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)






; Encoding query formula : forall (t: Type) (x: FStar.GhostSet.set t) (y: FStar.GhostSet.set t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y) <==>
;           Pulse.Lib.GhostSet.is_finite x /\ Pulse.Lib.GhostSet.is_finite y) ==>
;         p pure_result) ==>
;     (forall (b:
;         Prims.squash (Pulse.Lib.GhostSet.is_finite x /\ Pulse.Lib.GhostSet.is_finite y ==>
;             Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y)))
;         (any_result:
;         Prims.squash (Pulse.Lib.GhostSet.is_finite x /\ Pulse.Lib.GhostSet.is_finite y ==>
;             Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y)))
;         (b:
;         Prims.squash (Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y) ==>
;             Pulse.Lib.GhostSet.is_finite x))
;         (any_result:
;         Prims.squash (Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union x y) ==>
;             Pulse.Lib.GhostSet.is_finite x)).
;         (forall (x: t).
;             FStar.GhostSet.mem x (FStar.GhostSet.union x y) =
;             FStar.GhostSet.mem x (FStar.GhostSet.union y x)) /\
;         (forall (pure_result: Prims.unit).
;             FStar.GhostSet.equal (FStar.GhostSet.union x y) (FStar.GhostSet.union y x) ==>
;             (forall (b:
;                 Prims.squash (Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union y x) ==>
;                     Pulse.Lib.GhostSet.is_finite y))
;                 (any_result:
;                 Prims.squash (Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.union y x) ==>
;                     Pulse.Lib.GhostSet.is_finite y)).
;                 p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_union’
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
       (HasType @x0 (Tm_type uu___78))
       (HasType @x1 (FStar.GhostSet.set uu___78 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___78 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=Pulse.Lib.GhostSet.fsti(32,44-32,99); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
              (or
               label_2
               ;; def=Pulse.Lib.GhostSet.fsti(32,44-32,99); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
               (iff
                ;; def=Pulse.Lib.GhostSet.fsti(32,45-32,66); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                (Valid
                 ;; def=Pulse.Lib.GhostSet.fsti(32,45-32,66); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                 (Pulse.Lib.GhostSet.is_finite
                  uu___78
                  @x0
                  (FStar.GhostSet.union uu___78 @x0 @x1 @x2)))
                ;; def=Pulse.Lib.GhostSet.fsti(32,72-32,98); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                (and
                 ;; def=Pulse.Lib.GhostSet.fsti(32,72-32,83); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                 (Valid
                  ;; def=Pulse.Lib.GhostSet.fsti(32,72-32,83); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                  (Pulse.Lib.GhostSet.is_finite uu___78 @x0 @x1))
                 ;; def=Pulse.Lib.GhostSet.fsti(32,87-32,98); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                 (Valid
                  ;; def=Pulse.Lib.GhostSet.fsti(32,87-32,98); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                  (Pulse.Lib.GhostSet.is_finite uu___78 @x0 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 uu___78 @x0 @x1 @x2))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_340bc82fdf3b6d0aa4c82fdf5a2615a0 uu___78 @x0 @x1 @x2))
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
               (forall ((@x6 Term))
                (! (implies
                  (HasType @x6 (Tm_refine_5b01dda4e1f7bece7753c4e37423699a uu___78 @x0 @x1 @x2))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 (Tm_refine_5b01dda4e1f7bece7753c4e37423699a uu___78 @x0 @x1 @x2))
                     ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(64,2-64,19)
                     (and
                      ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.GhostSet.fst(64,2-64,19)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType @x8 @x0)
                         ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(64,2-64,19)
                         (or
                          label_3
                          ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(64,2-64,19)
                          (=
                           (FStar.GhostSet.mem
                            uu___78
                            @x0
                            @x8
                            (FStar.GhostSet.union uu___78 @x0 @x1 @x2))
                           (FStar.GhostSet.mem
                            uu___78
                            @x0
                            @x8
                            (FStar.GhostSet.union uu___78 @x0 @x2 @x1)))))
                        :qid @query.7))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(64,2-64,19)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 Prims.unit)
                          ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(64,2-64,19)
                          (Valid
                           ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(64,2-64,19)
                           (FStar.GhostSet.equal
                            uu___78
                            @x0
                            (FStar.GhostSet.union uu___78 @x0 @x1 @x2)
                            (FStar.GhostSet.union uu___78 @x0 @x2 @x1))))
                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType
                             @x9
                             (Tm_refine_5b01dda4e1f7bece7753c4e37423699a uu___78 @x0 @x2 @x1))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                            (forall ((@x10 Term))
                             (! (implies
                               (HasType
                                @x10
                                (Tm_refine_5b01dda4e1f7bece7753c4e37423699a uu___78 @x0 @x2 @x1))
                               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                               (Valid
                                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.GhostSet.fst(62,2-65,23)
                                (ApplyTT @x3 @x10)))
                              :qid @query.10)))
                           :qid @query.9)))
                        :qid @query.8))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_union, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.intersect (Universe Term Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
; Lemma: FStar.GhostSet.mem_intersect
;;; Fact-ids: Name FStar.GhostSet.mem_intersect; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      (HasType @x4 (FStar.GhostSet.set @u0 @x1)))
     ;; def=FStar.GhostSet.fsti(63,12-63,62); use=FStar.GhostSet.fsti(63,12-63,62)
     (=
      (FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.intersect @u0 @x1 @x3 @x4))
      (Prims.op_AmpAmp (FStar.GhostSet.mem @u0 @x1 @x2 @x3) (FStar.GhostSet.mem @u0 @x1 @x2 @x4))))
    :pattern ((FStar.GhostSet.mem @u0 @x1 @x2 (FStar.GhostSet.intersect @u0 @x1 @x3 @x4)))
    :qid lemma_FStar.GhostSet.mem_intersect))
  :named lemma_FStar.GhostSet.mem_intersect))
; Lemma: Pulse.Lib.GhostSet.is_finite_union
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_union; Namespace Pulse.Lib.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     ;; def=Pulse.Lib.GhostSet.fsti(32,44-32,99); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
     (iff
      ;; def=Pulse.Lib.GhostSet.fsti(32,45-32,66); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
      (Valid
       ;; def=Pulse.Lib.GhostSet.fsti(32,45-32,66); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
       (Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.union @u0 @x1 @x2 @x3)))
      ;; def=Pulse.Lib.GhostSet.fsti(32,72-32,98); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
      (and
       ;; def=Pulse.Lib.GhostSet.fsti(32,72-32,83); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fsti(32,72-32,83); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
        (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x2))
       ;; def=Pulse.Lib.GhostSet.fsti(32,87-32,98); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fsti(32,87-32,98); use=Pulse.Lib.GhostSet.fst(61,4-61,19)
        (Pulse.Lib.GhostSet.is_finite @u0 @x1 @x3)))))
    :pattern ((Pulse.Lib.GhostSet.is_finite @u0 @x1 (FStar.GhostSet.union @u0 @x1 @x2 @x3)))
    :qid lemma_Pulse.Lib.GhostSet.is_finite_union))
  :named lemma_Pulse.Lib.GhostSet.is_finite_union))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.intersect; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(33,4-33,13); use=FStar.GhostSet.fsti(33,4-33,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.intersect @u0 @x1 @x2 @x3) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.intersect @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.intersect))
  :named typing_FStar.GhostSet.intersect))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___134 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostSet.as_set @u0 @x1) (ApplyTT (Pulse.Lib.GhostSet.as_set@tok @u0) @x1))
    :pattern ((Pulse.Lib.GhostSet.as_set @u0 @x1))
    :qid @kick_partial_app_978413f16948cfa89f108d9de358f812))
  :named @kick_partial_app_978413f16948cfa89f108d9de358f812))

(declare-fun Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
  :named refinement_kinding_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Pulse.Lib.GhostSet.fst(38,22-38,73); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x3)
         ;; def=Pulse.Lib.GhostSet.fst(38,32-38,73); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
         (iff
          ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
          (Valid
           ;; def=Pulse.Lib.GhostSet.fst(38,32-38,46); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
           (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x1))
          ;; def=Pulse.Lib.GhostSet.fst(38,52-38,73); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
          (and
           ;; def=Pulse.Lib.GhostSet.fst(70,35-70,42); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
           (BoxBool_proj_0 (FStar.GhostSet.mem @u2 @x3 @x6 @x4))
           ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fst(38,59-38,73); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
            (FStar.List.Tot.Base.memP @u2 @x3 @x6 @x5)))))
        :qid refinement_interpretation_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
  :named refinement_interpretation_Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
; haseq for Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(38,9-38,76); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))
  :named haseqTm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb))



(declare-fun Tm_abs_2c174176ca47f872122771252bf84ad1 (Term Universe Term) Term)
; typing_Tm_abs_2c174176ca47f872122771252bf84ad1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(70,35-70,42); use=Pulse.Lib.GhostSet.fst(70,35-70,42)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2c174176ca47f872122771252bf84ad1 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2c174176ca47f872122771252bf84ad1 @x0 @u1 @x2))
    :qid typing_Tm_abs_2c174176ca47f872122771252bf84ad1))
  :named typing_Tm_abs_2c174176ca47f872122771252bf84ad1))
; interpretation_Tm_abs_2c174176ca47f872122771252bf84ad1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostSet.fst(70,35-70,42); use=Pulse.Lib.GhostSet.fst(70,35-70,42)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2c174176ca47f872122771252bf84ad1 @x1 @u2 @x3) @x0)
     (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_2c174176ca47f872122771252bf84ad1 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2c174176ca47f872122771252bf84ad1))
  :named interpretation_Tm_abs_2c174176ca47f872122771252bf84ad1))
; Encoding query formula : forall (t: Type) (x: FStar.GhostSet.set t) (y: FStar.GhostSet.set t).
;   (* - Could not prove post-condition *)
;   forall (_: Prims.squash (Pulse.Lib.GhostSet.is_finite x)).
;     (* - Could not prove post-condition *)
;     Pulse.Lib.GhostSet.is_finite x /\
;     (forall (any_result: FStar.GhostSet.set t).
;         x == any_result ==>
;         (forall (any_result: l: Prims.list t {x == Pulse.Lib.GhostSet.as_set l}).
;             Pulse.Lib.GhostSet.is_finite_elim x == any_result ==>
;             (forall (any_result:
;                 ys:
;                 Prims.list t
;                   { forall (x: t).
;                       FStar.List.Tot.Base.memP x ys <==>
;                       FStar.GhostSet.mem x y /\ FStar.List.Tot.Base.memP x any_result }).
;                 Pulse.Lib.GhostSet.list_filterP (fun a -> FStar.GhostSet.mem a y) any_result ==
;                 any_result ==>
;                 (forall (x: t).
;                     FStar.GhostSet.mem x (FStar.GhostSet.intersect x y) =
;                     FStar.GhostSet.mem x (Pulse.Lib.GhostSet.as_set any_result)) /\
;                 (forall (pure_result: Prims.unit).
;                     FStar.GhostSet.equal (FStar.GhostSet.intersect x y)
;                       (Pulse.Lib.GhostSet.as_set any_result) ==>
;                     Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.intersect x y)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_intersect_r’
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
       (HasType @x0 (Tm_type uu___134))
       (HasType @x1 (FStar.GhostSet.set uu___134 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___134 @x0)))
      ;; def=Pulse.Lib.GhostSet.fst(68,2-71,48); use=Pulse.Lib.GhostSet.fst(68,2-71,48)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Prims.squash (Pulse.Lib.GhostSet.is_finite uu___134 @x0 @x1)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
         (and
          ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(69,26-69,27)
          (or
           label_1
           ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(69,26-69,27)
           (Valid
            ;; def=Pulse.Lib.GhostSet.fsti(28,34-28,45); use=Pulse.Lib.GhostSet.fst(69,26-69,27)
            (Pulse.Lib.GhostSet.is_finite uu___134 @x0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (FStar.GhostSet.set uu___134 @x0))
              ;; def=Pulse.Lib.GhostSet.fsti(28,23-28,24); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
              (= @x1 @x4))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (Tm_refine_3fc6772fd43c662650d289d5446b9daa uu___134 @x1 @x0))
                 ;; def=Pulse.Lib.GhostSet.fst(69,6-69,27); use=Pulse.Lib.GhostSet.fst(69,6-69,27)
                 (= (Pulse.Lib.GhostSet.is_finite_elim uu___134 @x0 @x1) @x5))
                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(68,61-71,48)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 (Tm_refine_e3bcbc000d6b3548276b1ec4eb26e2cb uu___134 @x0 @x2 @x5))
                    ;; def=Pulse.Lib.GhostSet.fst(70,6-70,46); use=Pulse.Lib.GhostSet.fst(70,6-70,46)
                    (=
                     (Pulse.Lib.GhostSet.list_filterP
                      uu___134
                      @x0
                      (Tm_abs_2c174176ca47f872122771252bf84ad1 @x0 uu___134 @x2)
                      @x5)
                     @x6))
                   ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(71,2-71,19)
                   (and
                    ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.GhostSet.fst(71,2-71,19)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 @x0)
                       ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(71,2-71,19)
                       (or
                        label_2
                        ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(71,2-71,19)
                        (=
                         (FStar.GhostSet.mem
                          uu___134
                          @x0
                          @x7
                          (FStar.GhostSet.intersect uu___134 @x0 @x1 @x2))
                         (FStar.GhostSet.mem
                          uu___134
                          @x0
                          @x7
                          (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___134) @x0) @x6)))))
                      :qid @query.5))
                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(71,2-71,19)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType @x7 Prims.unit)
                        ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(71,2-71,19)
                        (Valid
                         ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(71,2-71,19)
                         (FStar.GhostSet.equal
                          uu___134
                          @x0
                          (FStar.GhostSet.intersect uu___134 @x0 @x1 @x2)
                          (ApplyTT (ApplyTT (Pulse.Lib.GhostSet.as_set@tok uu___134) @x0) @x6))))
                       ;; def=Pulse.Lib.GhostSet.fst(68,28-68,53); use=Pulse.Lib.GhostSet.fst(71,2-71,48)
                       (or
                        label_3
                        ;; def=Pulse.Lib.GhostSet.fst(68,28-68,53); use=Pulse.Lib.GhostSet.fst(71,2-71,48)
                        (Valid
                         ;; def=Pulse.Lib.GhostSet.fst(68,28-68,53); use=Pulse.Lib.GhostSet.fst(71,2-71,48)
                         (Pulse.Lib.GhostSet.is_finite
                          uu___134
                          @x0
                          (FStar.GhostSet.intersect uu___134 @x0 @x1 @x2)))))
                      :qid @query.6))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_intersect_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_9b417f7c9fdc7a2af07e127091212920 (Universe Term Term Term) Term)
; haseq for Tm_refine_9b417f7c9fdc7a2af07e127091212920
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_intersect_r; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9b417f7c9fdc7a2af07e127091212920 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9b417f7c9fdc7a2af07e127091212920 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9b417f7c9fdc7a2af07e127091212920))
  :named haseqTm_refine_9b417f7c9fdc7a2af07e127091212920))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_intersect_r; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9b417f7c9fdc7a2af07e127091212920 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
      (implies
       ;; def=Pulse.Lib.GhostSet.fst(68,12-68,23); use=FStar.Classical.Sugar.fsti(122,0-126,28)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fst(68,12-68,23); use=FStar.Classical.Sugar.fsti(122,0-126,28)
        (Pulse.Lib.GhostSet.is_finite @u2 @x3 @x4))
       ;; def=Pulse.Lib.GhostSet.fst(68,28-68,53); use=FStar.Classical.Sugar.fsti(122,0-126,28)
       (Valid
        ;; def=Pulse.Lib.GhostSet.fst(68,28-68,53); use=FStar.Classical.Sugar.fsti(122,0-126,28)
        (Pulse.Lib.GhostSet.is_finite @u2 @x3 (FStar.GhostSet.intersect @u2 @x3 @x4 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9b417f7c9fdc7a2af07e127091212920 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9b417f7c9fdc7a2af07e127091212920))
  :named refinement_interpretation_Tm_refine_9b417f7c9fdc7a2af07e127091212920))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.GhostSet.is_finite_intersect_r; Namespace Pulse.Lib.GhostSet
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(126,16-126,27); use=FStar.Classical.Sugar.fsti(126,16-126,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9b417f7c9fdc7a2af07e127091212920 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9b417f7c9fdc7a2af07e127091212920 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9b417f7c9fdc7a2af07e127091212920))
  :named refinement_kinding_Tm_refine_9b417f7c9fdc7a2af07e127091212920))
(push) ;; push{1
; universe local constant
(declare-fun uu___78 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (t: Type) (x: FStar.GhostSet.set t) (y: FStar.GhostSet.set t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (Pulse.Lib.GhostSet.is_finite x \/ Pulse.Lib.GhostSet.is_finite y ==>
;           Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.intersect x y)) ==>
;         p pure_result) ==>
;     (forall (b:
;         Prims.squash (Pulse.Lib.GhostSet.is_finite x ==>
;             Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.intersect x y)))
;         (any_result:
;         Prims.squash (Pulse.Lib.GhostSet.is_finite x ==>
;             Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.intersect x y))).
;         (forall (x: t).
;             FStar.GhostSet.mem x (FStar.GhostSet.intersect x y) =
;             FStar.GhostSet.mem x (FStar.GhostSet.intersect y x)) /\
;         (forall (pure_result: Prims.unit).
;             FStar.GhostSet.equal (FStar.GhostSet.intersect x y) (FStar.GhostSet.intersect y x) ==>
;             (forall (b:
;                 Prims.squash (Pulse.Lib.GhostSet.is_finite y ==>
;                     Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.intersect y x)))
;                 (any_result:
;                 Prims.squash (Pulse.Lib.GhostSet.is_finite y ==>
;                     Pulse.Lib.GhostSet.is_finite (FStar.GhostSet.intersect y x))).
;                 p any_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_finite_intersect’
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
       (HasType @x0 (Tm_type uu___78))
       (HasType @x1 (FStar.GhostSet.set uu___78 @x0))
       (HasType @x2 (FStar.GhostSet.set uu___78 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=Pulse.Lib.GhostSet.fsti(33,49-33,75); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
               (or
                ;; def=Pulse.Lib.GhostSet.fsti(33,49-33,60); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                (Valid
                 ;; def=Pulse.Lib.GhostSet.fsti(33,49-33,60); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                 (Pulse.Lib.GhostSet.is_finite uu___78 @x0 @x1))
                ;; def=Pulse.Lib.GhostSet.fsti(33,64-33,75); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                (Valid
                 ;; def=Pulse.Lib.GhostSet.fsti(33,64-33,75); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                 (Pulse.Lib.GhostSet.is_finite uu___78 @x0 @x2)))
               ;; def=Pulse.Lib.GhostSet.fsti(33,80-33,105); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
               (or
                label_2
                ;; def=Pulse.Lib.GhostSet.fsti(33,80-33,105); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                (Valid
                 ;; def=Pulse.Lib.GhostSet.fsti(33,80-33,105); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                 (Pulse.Lib.GhostSet.is_finite
                  uu___78
                  @x0
                  (FStar.GhostSet.intersect uu___78 @x0 @x1 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_9b417f7c9fdc7a2af07e127091212920 uu___78 @x0 @x1 @x2))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (Tm_refine_9b417f7c9fdc7a2af07e127091212920 uu___78 @x0 @x1 @x2))
               ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.GhostSet.fst(75,2-75,19)
               (and
                ;; def=FStar.GhostSet.fsti(92,15-92,46); use=Pulse.Lib.GhostSet.fst(75,2-75,19)
                (forall ((@x6 Term))
                 (! (implies
                   (HasType @x6 @x0)
                   ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(75,2-75,19)
                   (or
                    label_3
                    ;; def=FStar.GhostSet.fsti(92,26-92,45); use=Pulse.Lib.GhostSet.fst(75,2-75,19)
                    (=
                     (FStar.GhostSet.mem
                      uu___78
                      @x0
                      @x6
                      (FStar.GhostSet.intersect uu___78 @x0 @x1 @x2))
                     (FStar.GhostSet.mem
                      uu___78
                      @x0
                      @x6
                      (FStar.GhostSet.intersect uu___78 @x0 @x2 @x1)))))
                  :qid @query.5))
                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostSet.fst(75,2-75,19)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.unit)
                    ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(75,2-75,19)
                    (Valid
                     ;; def=FStar.GhostSet.fsti(93,13-93,26); use=Pulse.Lib.GhostSet.fst(75,2-75,19)
                     (FStar.GhostSet.equal
                      uu___78
                      @x0
                      (FStar.GhostSet.intersect uu___78 @x0 @x1 @x2)
                      (FStar.GhostSet.intersect uu___78 @x0 @x2 @x1))))
                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                   (forall ((@x7 Term))
                    (! (implies
                      (HasType @x7 (Tm_refine_9b417f7c9fdc7a2af07e127091212920 uu___78 @x0 @x2 @x1))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                      (forall ((@x8 Term))
                       (! (implies
                         (HasType
                          @x8
                          (Tm_refine_9b417f7c9fdc7a2af07e127091212920 uu___78 @x0 @x2 @x1))
                         ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.GhostSet.fst(74,2-76,27)
                          (ApplyTT @x3 @x8)))
                        :qid @query.8)))
                     :qid @query.7)))
                  :qid @query.6))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.GhostSet.is_finite_intersect, 1)
; STATUS: unsat
