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

(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.mem (Universe Term Term Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun FStar.GhostSet.subset (Universe Term Term Term) Term)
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
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.inames_subset (Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 (Term Universe Term Term) Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.GhostSet.subset
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.GhostSet.subset @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.GhostSet.subset))
  :named defn_equation_FStar.GhostSet.subset))
; Equation for FStar.GhostSet.subset
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.GhostSet.subset @u0 @x1 @x2 @x3))
     ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(43,62-43,70); use=FStar.GhostSet.fsti(43,62-43,70)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(43,75-43,83); use=FStar.GhostSet.fsti(43,75-43,83)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid equation_FStar.GhostSet.subset.1)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid equation_FStar.GhostSet.subset))
  :named equation_FStar.GhostSet.subset))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.Lib.Core.emp_inames
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
     (Pulse.Lib.Core.emp_inames @u0)
     (FStar.GhostSet.empty U_zero Pulse.Lib.Core.iname))
    :pattern
     (;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
      (Pulse.Lib.Core.emp_inames @u0))
    :qid equation_Pulse.Lib.Core.emp_inames))
  :named equation_Pulse.Lib.Core.emp_inames))
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; Equation for Pulse.Lib.Core.inames_subset
;;; Fact-ids: Name Pulse.Lib.Core.inames_subset; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(187,4-187,17); use=Pulse.Lib.Core.fsti(187,4-187,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Lib.Core.inames_subset @x0 @x1)
     (FStar.GhostSet.subset U_zero Pulse.Lib.Core.iname @x0 @x1))
    :pattern ((Pulse.Lib.Core.inames_subset @x0 @x1))
    :qid equation_Pulse.Lib.Core.inames_subset))
  :named equation_Pulse.Lib.Core.inames_subset))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.iname))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.inames))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named function_token_typing_Pulse.Lib.Core.timeless_emp))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x3))
      (Prims.b2t (FStar.GhostSet.mem @u2 @x1 @x0 @x4))))
    :pattern ((ApplyTT (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
  :named interpretation_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(43,62-43,70); use=FStar.GhostSet.fsti(43,62-43,70)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(43,75-43,83); use=FStar.GhostSet.fsti(43,75-43,83)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid l_quant_interp_18fe556641080ba484831879e13990b0.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_18fe556641080ba484831879e13990b0))
  :named l_quant_interp_18fe556641080ba484831879e13990b0))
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
; Lemma: FStar.GhostSet.mem_subset
;;; Fact-ids: Name FStar.GhostSet.mem_subset; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(72,13-72,46); use=FStar.GhostSet.fsti(72,13-72,46)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          ;; def=FStar.GhostSet.fsti(72,24-72,32); use=FStar.GhostSet.fsti(72,24-72,32)
          (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
         ;; def=FStar.GhostSet.fsti(72,37-72,45); use=FStar.GhostSet.fsti(72,37-72,45)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
        :qid lemma_FStar.GhostSet.mem_subset.1)))
     ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fsti(73,12-73,26)
     (Valid
      ;; def=FStar.GhostSet.fsti(73,12-73,26); use=FStar.GhostSet.fsti(73,12-73,26)
      (FStar.GhostSet.subset @u0 @x1 @x2 @x3)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.mem_subset))
  :named lemma_FStar.GhostSet.mem_subset))
; Lemma: FStar.GhostSet.subset_mem
;;; Fact-ids: Name FStar.GhostSet.subset_mem; Namespace FStar.GhostSet
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1))
      ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fsti(77,13-77,27)
      (Valid
       ;; def=FStar.GhostSet.fsti(77,13-77,27); use=FStar.GhostSet.fsti(77,13-77,27)
       (FStar.GhostSet.subset @u0 @x1 @x2 @x3)))
     ;; def=FStar.GhostSet.fsti(78,12-78,45); use=FStar.GhostSet.fsti(78,12-78,45)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.GhostSet.fsti(78,23-78,31); use=FStar.GhostSet.fsti(78,23-78,31)
         (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x2)))
        ;; def=FStar.GhostSet.fsti(78,36-78,44); use=FStar.GhostSet.fsti(78,36-78,44)
        (BoxBool_proj_0 (FStar.GhostSet.mem @u0 @x1 @x4 @x3)))
       :qid lemma_FStar.GhostSet.subset_mem.1)))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid lemma_FStar.GhostSet.subset_mem))
  :named lemma_FStar.GhostSet.subset_mem))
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
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
  :named non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,5-43,11); use=FStar.GhostSet.fsti(43,5-43,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.GhostSet.set @u0 @x1))
      (HasType @x3 (FStar.GhostSet.set @u0 @x1)))
     (HasType (FStar.GhostSet.subset @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.GhostSet.subset @u0 @x1 @x2 @x3))
    :qid typing_FStar.GhostSet.subset))
  :named typing_FStar.GhostSet.subset))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp_inames @u0) Pulse.Lib.Core.inames)
    :pattern ((Pulse.Lib.Core.emp_inames @u0))
    :qid typing_Pulse.Lib.Core.emp_inames))
  :named typing_Pulse.Lib.Core.emp_inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames_subset; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(187,4-187,17); use=Pulse.Lib.Core.fsti(187,4-187,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.inames) (HasType @x1 Pulse.Lib.Core.inames))
     (HasType (Pulse.Lib.Core.inames_subset @x0 @x1) Prims.prop))
    :pattern ((Pulse.Lib.Core.inames_subset @x0 @x1))
    :qid typing_Pulse.Lib.Core.inames_subset))
  :named typing_Pulse.Lib.Core.inames_subset))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(73,4-73,12); use=Pulse.Lib.Core.fsti(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.timeless @x0) Prims.prop))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid typing_Pulse.Lib.Core.timeless))
  :named typing_Pulse.Lib.Core.timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named typing_Pulse.Lib.Core.timeless_emp))
; typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665
;;; Fact-ids: Name FStar.GhostSet.subset; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(43,52-43,83); use=FStar.GhostSet.fsti(43,52-43,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a12b467fc4c71e7c452d5c171cdf1665 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
  :named typing_Tm_abs_a12b467fc4c71e7c452d5c171cdf1665))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (is: Pulse.Lib.Core.inames) (p: Pulse.Lib.Core.slprop) (__: Prims.unit) (_: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.Util.fst(14,29-14,29): check_return
; @Pulse.Lib.Trade.Util.fst(14,29-14,29): Tm_Return
; @Pulse.Lib.Trade.Util.fst(14,29-14,29): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.Util.fst(14,2-14,31): check_bind
; @Pulse.Lib.Trade.Util.fst(14,2-14,31): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(14,2-14,31): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.refl] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Prims.unit)
       (HasType @x3 Prims.unit))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.refl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Trade.trade (Term Term Term) Term)
(declare-fun Tm_refine_0dee8cb03258a67c2f7ec66427696212 (Term Term) Term)
; haseq for Tm_refine_0dee8cb03258a67c2f7ec66427696212
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1))))
    :qid haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named haseqTm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
      (= @x2 @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_interpretation_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.elim_slprop_equiv; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(104,62-104,70); use=Pulse.Lib.Core.fsti(104,62-104,70)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
  :named refinement_kinding_Tm_refine_0dee8cb03258a67c2f7ec66427696212))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Trade.trade; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fsti(29,4-29,9); use=Pulse.Lib.Trade.fsti(29,4-29,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Trade.trade @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Trade.trade @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Trade.trade))
  :named typing_Pulse.Lib.Trade.trade))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (p == q))
;   (__: Prims.unit).
;   Pulse.Lib.Trade.trade p p == Pulse.Lib.Trade.trade p q
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.refl'] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2))
       (HasType @x4 Prims.unit))
      ;; def=Pulse.Lib.Trade.Util.fst(25,11-25,35); use=Pulse.Lib.Trade.Util.fst(25,11-25,35)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.Util.fst(25,11-25,35); use=Pulse.Lib.Trade.Util.fst(25,11-25,35)
       (= (Pulse.Lib.Trade.trade @x0 @x1 @x1) (Pulse.Lib.Trade.trade @x0 @x1 @x2))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.refl', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Core.slprop_equivs (Term) Term)
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_star))
  :named lemma_Pulse.Lib.Core.timeless_star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(87,6-87,8); use=Pulse.Lib.Core.fsti(87,6-87,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_97b18575e3e2f561c8529578c86b8719 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_97b18575e3e2f561c8529578c86b8719 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(158,2-162,3); use=Pulse.Lib.Trade.Util.fst(44,2-44,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(159,6-159,52); use=Pulse.Lib.Trade.Util.fst(44,2-44,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Pulse.Lib.Core.slprop)
          (HasType @x3 Pulse.Lib.Core.slprop)
          (HasType @x4 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Trade.Util.fst(44,2-44,15)
         (=
          (Pulse.Lib.Core.op_Star_Star @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4))
          (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x2 @x3) @x4)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.1))
      ;; def=Pulse.Lib.Core.fsti(160,6-160,36); use=Pulse.Lib.Trade.Util.fst(44,2-44,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Pulse.Lib.Core.slprop) (HasType @x3 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Trade.Util.fst(44,2-44,15)
         (= (Pulse.Lib.Core.op_Star_Star @x2 @x3) (Pulse.Lib.Core.op_Star_Star @x3 @x2)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.2))
      ;; def=Pulse.Lib.Core.fsti(161,6-161,31); use=Pulse.Lib.Trade.Util.fst(44,2-44,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.slprop)
         ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Trade.Util.fst(44,2-44,15)
         (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x2) @x2))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.3))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719))
    :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
  :named refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; haseq for Tm_refine_97b18575e3e2f561c8529578c86b8719
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_97b18575e3e2f561c8529578c86b8719))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_97b18575e3e2f561c8529578c86b8719))
(declare-fun Tm_refine_fc45601ef22037f0b968211273c9c7a3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(44,16-44,18); use=Pulse.Lib.Trade.Util.fst(44,2-44,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(44,16-44,18); use=Pulse.Lib.Trade.Util.fst(44,2-44,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.Util.fst(44,16-44,18); use=Pulse.Lib.Trade.Util.fst(44,2-44,18)
      (= @x2 (Pulse.Lib.Core.slprop_equivs Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2)))
    :qid refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; haseq for Tm_refine_fc45601ef22037f0b968211273c9c7a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(44,16-44,18); use=Pulse.Lib.Trade.Util.fst(44,2-44,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0))))
    :qid haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.Core.slprop)
;   (__:
;   _:
;   Prims.unit
;     { (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;           p ** q ** r == (p ** q) ** r) /\
;       (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;       (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) })
;   (__: Prims.squash (__ == Pulse.Lib.Core.slprop_equivs ())).
;   Pulse.Lib.Trade.trade (p ** q) r == Pulse.Lib.Trade.trade (q ** p) r
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.comm_l] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Tm_refine_97b18575e3e2f561c8529578c86b8719)
       (HasType @x5 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x4)))
      ;; def=Pulse.Lib.Trade.Util.fst(45,11-45,42); use=Pulse.Lib.Trade.Util.fst(45,11-45,42)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.Util.fst(45,11-45,42); use=Pulse.Lib.Trade.Util.fst(45,11-45,42)
       (=
        (Pulse.Lib.Trade.trade @x0 (Pulse.Lib.Core.op_Star_Star @x1 @x2) @x3)
        (Pulse.Lib.Trade.trade @x0 (Pulse.Lib.Core.op_Star_Star @x2 @x1) @x3))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.comm_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_97b18575e3e2f561c8529578c86b8719 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_97b18575e3e2f561c8529578c86b8719 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(158,2-162,3); use=Pulse.Lib.Trade.Util.fst(53,2-53,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(159,6-159,52); use=Pulse.Lib.Trade.Util.fst(53,2-53,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Pulse.Lib.Core.slprop)
          (HasType @x3 Pulse.Lib.Core.slprop)
          (HasType @x4 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Trade.Util.fst(53,2-53,15)
         (=
          (Pulse.Lib.Core.op_Star_Star @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4))
          (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x2 @x3) @x4)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.1))
      ;; def=Pulse.Lib.Core.fsti(160,6-160,36); use=Pulse.Lib.Trade.Util.fst(53,2-53,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Pulse.Lib.Core.slprop) (HasType @x3 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Trade.Util.fst(53,2-53,15)
         (= (Pulse.Lib.Core.op_Star_Star @x2 @x3) (Pulse.Lib.Core.op_Star_Star @x3 @x2)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.2))
      ;; def=Pulse.Lib.Core.fsti(161,6-161,31); use=Pulse.Lib.Trade.Util.fst(53,2-53,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.slprop)
         ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Trade.Util.fst(53,2-53,15)
         (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x2) @x2))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.3))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719))
    :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
  :named refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; haseq for Tm_refine_97b18575e3e2f561c8529578c86b8719
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_97b18575e3e2f561c8529578c86b8719))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_97b18575e3e2f561c8529578c86b8719))
(declare-fun Tm_refine_fc45601ef22037f0b968211273c9c7a3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(53,16-53,18); use=Pulse.Lib.Trade.Util.fst(53,2-53,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(53,16-53,18); use=Pulse.Lib.Trade.Util.fst(53,2-53,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.Util.fst(53,16-53,18); use=Pulse.Lib.Trade.Util.fst(53,2-53,18)
      (= @x2 (Pulse.Lib.Core.slprop_equivs Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2)))
    :qid refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; haseq for Tm_refine_fc45601ef22037f0b968211273c9c7a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(53,16-53,18); use=Pulse.Lib.Trade.Util.fst(53,2-53,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0))))
    :qid haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p: Pulse.Lib.Core.slprop)
;   (q: Pulse.Lib.Core.slprop)
;   (r: Pulse.Lib.Core.slprop)
;   (__:
;   _:
;   Prims.unit
;     { (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;           p ** q ** r == (p ** q) ** r) /\
;       (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;       (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) })
;   (__: Prims.squash (__ == Pulse.Lib.Core.slprop_equivs ())).
;   Pulse.Lib.Trade.trade p (q ** r) == Pulse.Lib.Trade.trade p (r ** q)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.comm_r] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Tm_refine_97b18575e3e2f561c8529578c86b8719)
       (HasType @x5 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x4)))
      ;; def=Pulse.Lib.Trade.Util.fst(54,11-54,42); use=Pulse.Lib.Trade.Util.fst(54,11-54,42)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.Util.fst(54,11-54,42); use=Pulse.Lib.Trade.Util.fst(54,11-54,42)
       (=
        (Pulse.Lib.Trade.trade @x0 @x1 (Pulse.Lib.Core.op_Star_Star @x2 @x3))
        (Pulse.Lib.Trade.trade @x0 @x1 (Pulse.Lib.Core.op_Star_Star @x3 @x2)))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.comm_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_97b18575e3e2f561c8529578c86b8719 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_97b18575e3e2f561c8529578c86b8719 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(158,2-162,3); use=Pulse.Lib.Trade.Util.fst(131,2-131,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(159,6-159,52); use=Pulse.Lib.Trade.Util.fst(131,2-131,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Pulse.Lib.Core.slprop)
          (HasType @x3 Pulse.Lib.Core.slprop)
          (HasType @x4 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Trade.Util.fst(131,2-131,15)
         (=
          (Pulse.Lib.Core.op_Star_Star @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4))
          (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x2 @x3) @x4)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.1))
      ;; def=Pulse.Lib.Core.fsti(160,6-160,36); use=Pulse.Lib.Trade.Util.fst(131,2-131,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Pulse.Lib.Core.slprop) (HasType @x3 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Trade.Util.fst(131,2-131,15)
         (= (Pulse.Lib.Core.op_Star_Star @x2 @x3) (Pulse.Lib.Core.op_Star_Star @x3 @x2)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.2))
      ;; def=Pulse.Lib.Core.fsti(161,6-161,31); use=Pulse.Lib.Trade.Util.fst(131,2-131,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.slprop)
         ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Trade.Util.fst(131,2-131,15)
         (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x2) @x2))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.3))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719))
    :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
  :named refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; haseq for Tm_refine_97b18575e3e2f561c8529578c86b8719
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_97b18575e3e2f561c8529578c86b8719))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_97b18575e3e2f561c8529578c86b8719))
(declare-fun Tm_refine_fc45601ef22037f0b968211273c9c7a3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(131,16-131,18); use=Pulse.Lib.Trade.Util.fst(131,2-131,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(131,16-131,18); use=Pulse.Lib.Trade.Util.fst(131,2-131,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.Util.fst(131,16-131,18); use=Pulse.Lib.Trade.Util.fst(131,2-131,18)
      (= @x2 (Pulse.Lib.Core.slprop_equivs Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2)))
    :qid refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; haseq for Tm_refine_fc45601ef22037f0b968211273c9c7a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(131,16-131,18); use=Pulse.Lib.Trade.Util.fst(131,2-131,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0))))
    :qid haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (p: Pulse.Lib.Core.slprop)
;   (__: Prims.unit)
;   (__:
;   _:
;   Prims.unit
;     { (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;           p ** q ** r == (p ** q) ** r) /\
;       (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;       (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) })
;   (__: Prims.squash (__ == Pulse.Lib.Core.slprop_equivs ())).
;   Pulse.Lib.Trade.trade (p ** p1) (p ** p2) == Pulse.Lib.Trade.trade (p1 ** p) (p2 ** p)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.reg_r] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 Tm_refine_97b18575e3e2f561c8529578c86b8719)
       (HasType @x6 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x5)))
      ;; def=Pulse.Lib.Trade.Util.fst(132,11-133,13); use=Pulse.Lib.Trade.Util.fst(132,11-133,13)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.Util.fst(132,11-133,13); use=Pulse.Lib.Trade.Util.fst(132,11-133,13)
       (=
        (Pulse.Lib.Trade.trade
         @x0
         (Pulse.Lib.Core.op_Star_Star @x3 @x1)
         (Pulse.Lib.Core.op_Star_Star @x3 @x2))
        (Pulse.Lib.Trade.trade
         @x0
         (Pulse.Lib.Core.op_Star_Star @x1 @x3)
         (Pulse.Lib.Core.op_Star_Star @x2 @x3)))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.reg_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_97b18575e3e2f561c8529578c86b8719 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_97b18575e3e2f561c8529578c86b8719 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(158,2-162,3); use=Pulse.Lib.Trade.Util.fst(156,2-156,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(159,6-159,52); use=Pulse.Lib.Trade.Util.fst(156,2-156,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Pulse.Lib.Core.slprop)
          (HasType @x3 Pulse.Lib.Core.slprop)
          (HasType @x4 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Trade.Util.fst(156,2-156,15)
         (=
          (Pulse.Lib.Core.op_Star_Star @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4))
          (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x2 @x3) @x4)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.1))
      ;; def=Pulse.Lib.Core.fsti(160,6-160,36); use=Pulse.Lib.Trade.Util.fst(156,2-156,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Pulse.Lib.Core.slprop) (HasType @x3 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Trade.Util.fst(156,2-156,15)
         (= (Pulse.Lib.Core.op_Star_Star @x2 @x3) (Pulse.Lib.Core.op_Star_Star @x3 @x2)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.2))
      ;; def=Pulse.Lib.Core.fsti(161,6-161,31); use=Pulse.Lib.Trade.Util.fst(156,2-156,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.slprop)
         ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Trade.Util.fst(156,2-156,15)
         (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x2) @x2))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.3))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719))
    :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
  :named refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; haseq for Tm_refine_97b18575e3e2f561c8529578c86b8719
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_97b18575e3e2f561c8529578c86b8719))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_97b18575e3e2f561c8529578c86b8719))
(declare-fun Tm_refine_fc45601ef22037f0b968211273c9c7a3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(156,16-156,18); use=Pulse.Lib.Trade.Util.fst(156,2-156,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(156,16-156,18); use=Pulse.Lib.Trade.Util.fst(156,2-156,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Trade.Util.fst(156,16-156,18); use=Pulse.Lib.Trade.Util.fst(156,2-156,18)
      (= @x2 (Pulse.Lib.Core.slprop_equivs Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2)))
    :qid refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; haseq for Tm_refine_fc45601ef22037f0b968211273c9c7a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Trade.Util.fst(156,16-156,18); use=Pulse.Lib.Trade.Util.fst(156,2-156,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0))))
    :qid haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (p: Pulse.Lib.Core.slprop)
;   (__: Prims.unit)
;   (__:
;   _:
;   Prims.unit
;     { (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;           p ** q ** r == (p ** q) ** r) /\
;       (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;       (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) })
;   (__: Prims.squash (__ == Pulse.Lib.Core.slprop_equivs ())).
;   p ** p2 == p2 ** p
; Context: While encoding a query
; @Pulse.Lib.Trade.Util.fst(157,2-157,31): st
; @Pulse.Lib.Trade.Util.fst(157,2-157,31): Tm_ST
; @Pulse.Lib.Trade.Util.fst(157,2-158,22): check_bind
; @Pulse.Lib.Trade.Util.fst(157,2-158,22): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(157,2-158,22): check_bind
; @Pulse.Lib.Trade.Util.fst(157,2-158,22): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(156,2-158,22): check_bind
; @Pulse.Lib.Trade.Util.fst(156,2-158,22): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(155,2-158,22): check_bind
; @Pulse.Lib.Trade.Util.fst(155,2-158,22): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(155,2-158,22): check_bind
; @Pulse.Lib.Trade.Util.fst(155,2-158,22): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(155,2-158,22): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.weak_concl_r] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 Pulse.Lib.Core.slprop)
       (HasType @x4 Prims.unit)
       (HasType @x5 Tm_refine_97b18575e3e2f561c8529578c86b8719)
       (HasType @x6 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x5)))
      ;; def=Pulse.Lib.Trade.Util.fst(157,13-157,30); use=Pulse.Lib.Trade.Util.fst(157,2-157,30)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.Util.fst(157,13-157,30); use=Pulse.Lib.Trade.Util.fst(157,2-157,30)
       (= (Pulse.Lib.Core.op_Star_Star @x3 @x2) (Pulse.Lib.Core.op_Star_Star @x2 @x3))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.weak_concl_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (p1 == p2)).
;   p1 == p2
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.rewrite_with_trade] (...)’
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
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2)))
      ;; def=Pulse.Lib.Trade.Util.fst(183,10-183,18); use=Pulse.Lib.Trade.Util.fst(183,10-183,18)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.Util.fst(183,10-183,18); use=Pulse.Lib.Trade.Util.fst(183,10-183,18)
       (= @x1 @x2)))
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

; QUERY ID: (Pulse.Lib.Trade.Util.rewrite_with_trade, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (p1 == p2))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (_: Prims.unit).
;   p2 == p1
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.rewrite_with_trade] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2))
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit))
      ;; def=Pulse.Lib.Trade.Util.fst(184,40-184,48); use=Pulse.Lib.Trade.Util.fst(184,40-184,48)
      (or
       label_1
       ;; def=Pulse.Lib.Trade.Util.fst(184,40-184,48); use=Pulse.Lib.Trade.Util.fst(184,40-184,48)
       (= @x2 @x1)))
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

; QUERY ID: (Pulse.Lib.Trade.Util.rewrite_with_trade, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (p1 == p2))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (_: Prims.unit)
;   (__: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): check_return
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_Return
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): check_bind
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): check_assert
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.Util.fst(184,2-184,50): check_bind
; @Pulse.Lib.Trade.Util.fst(184,2-184,50): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): check_bind
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): check_assert
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.Util.fst(183,2-184,51): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.rewrite_with_trade] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2))
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit)
       (HasType @x7 Prims.unit))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.rewrite_with_trade, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (is: Pulse.Lib.Core.inames)
;   (p1: Pulse.Lib.Core.slprop)
;   (p2: Pulse.Lib.Core.slprop)
;   (__: Prims.squash (p1 == p2))
;   (__: Prims.unit)
;   (__: Prims.unit)
;   (_: Prims.unit).
;   Pulse.Lib.Core.inames_subset Pulse.Lib.Core.emp_inames is
; Context: While encoding a query
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_Rewrite
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): check_bind
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): check_assert
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.Util.fst(184,32-184,48): Tm_ForwardJumpLabel
; @Pulse.Lib.Trade.Util.fst(184,2-184,50): check_bind
; @Pulse.Lib.Trade.Util.fst(184,2-184,50): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): check_bind
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): Tm_Bind
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): check_assert
; @Pulse.Lib.Trade.Util.fst(183,2-183,18): Tm_ProofHintWithBinders
; @Pulse.Lib.Trade.Util.fst(183,2-184,51): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Trade.Util.rewrite_with_trade] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Lib.Core.inames)
       (HasType @x1 Pulse.Lib.Core.slprop)
       (HasType @x2 Pulse.Lib.Core.slprop)
       (HasType @x3 (Tm_refine_0dee8cb03258a67c2f7ec66427696212 @x1 @x2))
       (HasType @x4 Prims.unit)
       (HasType @x5 Prims.unit)
       (HasType @x6 Prims.unit))
      (or label_1 (Valid (Pulse.Lib.Core.inames_subset (Pulse.Lib.Core.emp_inames Dummy_value) @x0))))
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

; QUERY ID: (Pulse.Lib.Trade.Util.rewrite_with_trade, 4)
; STATUS: unsat
