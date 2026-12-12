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

(declare-fun
 FStar.BigOps.map_op_
 (Universe Universe Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun FStar.List.Tot.Base.fold_right_gtot (Universe Universe Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term Term)
 Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_638a4a2e58f9d09af04758389e0a204c (Term Term Universe Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: a -> Prims.GTot b
(declare-fun Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd (Term Term Universe Universe) Term)
; _: a -> _: b -> Prims.GTot b
(declare-fun Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 (Term Term Universe Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_correspondence_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :pattern
     ((FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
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
; interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
  :named FStar.List.Tot.Base_interpretation_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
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
; Equation for FStar.BigOps.map_op'
;;; Fact-ids: Name FStar.BigOps.map_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(67,4-67,11); use=FStar.BigOps.fsti(67,4-67,11)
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
   (! (=
     (FStar.BigOps.map_op_ @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (FStar.List.Tot.Base.fold_right_gtot
      @u0
      @u2
      @x3
      @x5
      @x8
      (Tm_abs_638a4a2e58f9d09af04758389e0a204c @x3 @x5 @u0 @u2 @x6 @x7)
      @x9))
    :pattern ((FStar.BigOps.map_op_ @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid equation_FStar.BigOps.map_op_))
  :named equation_FStar.BigOps.map_op_))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.fold_right_gtot
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Prims.list @u1 @x3))
      (HasType @x6 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x3 @x4 @u1 @u2))
      (HasType @x7 @x4))
     (=
      (FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (let ((@lb8 @x5))
       (ite
        (is-Prims.Nil @lb8)
        @x7
        (ite
         (is-Prims.Cons @lb8)
         (ApplyTT
          (ApplyTT @x6 (Prims.Cons_@hd @lb8))
          (FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented
           @u0
           @u1
           @u2
           @x3
           @x4
           (Prims.Cons_@tl @lb8)
           @x6
           @x7))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_with_fuel_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; interpretation_Tm_abs_638a4a2e58f9d09af04758389e0a204c
;;; Fact-ids: Name FStar.BigOps.map_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(68,42-68,56); use=FStar.BigOps.fsti(68,42-68,56)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_638a4a2e58f9d09af04758389e0a204c @x2 @x3 @u4 @u5 @x6 @x7) @x0) @x1)
     (ApplyTT (ApplyTT @x6 (ApplyTT @x7 @x0)) @x1))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_638a4a2e58f9d09af04758389e0a204c @x2 @x3 @u4 @u5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_638a4a2e58f9d09af04758389e0a204c))
  :named interpretation_Tm_abs_638a4a2e58f9d09af04758389e0a204c))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Prims.list @u1 @x3))
      (HasType @x6 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x3 @x4 @u1 @u2))
      (HasType @x7 @x4))
     (HasType
      (FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      @x4))
    :pattern
     ((FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.fold_right_gtot.fuel_instrumented))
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
;;; Fact-ids: Name FStar.BigOps.map_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(67,4-67,11); use=FStar.BigOps.fsti(67,4-67,11)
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
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x4 @x5 @u1 @u2))
      (HasType @x7 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x3 @x4 @u0 @u1))
      (HasType @x8 (Prims.list @u0 @x3))
      (HasType @x9 @x5))
     (HasType (FStar.BigOps.map_op_ @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9) @x5))
    :pattern ((FStar.BigOps.map_op_ @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_FStar.BigOps.map_op_))
  :named typing_FStar.BigOps.map_op_))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,8-201,23); use=FStar.List.Tot.Base.fst(201,8-201,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Prims.list @u0 @x2))
      (HasType @x5 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x2 @x3 @u0 @u1))
      (HasType @x6 @x3))
     (HasType (FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x3))
    :pattern ((FStar.List.Tot.Base.fold_right_gtot @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.List.Tot.Base.fold_right_gtot))
  :named typing_FStar.List.Tot.Base.fold_right_gtot))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
; typing_Tm_abs_638a4a2e58f9d09af04758389e0a204c
;;; Fact-ids: Name FStar.BigOps.map_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(68,42-68,56); use=FStar.BigOps.fsti(68,42-68,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_638a4a2e58f9d09af04758389e0a204c @x0 @x1 @u2 @u3 @x4 @x5)
     (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_638a4a2e58f9d09af04758389e0a204c @x0 @x1 @u2 @u3 @x4 @x5))
    :qid typing_Tm_abs_638a4a2e58f9d09af04758389e0a204c))
  :named typing_Tm_abs_638a4a2e58f9d09af04758389e0a204c))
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
(declare-fun uu___108 () Universe)
; universe local constant
(declare-fun uu___109 () Universe)
; universe local constant
(declare-fun uu___110 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (op: (_: b -> _: c -> Prims.GTot c))
;   (f: (_: a -> Prims.GTot b))
;   (z: c).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BigOps.map_op' op f [] z == z ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_op'_nil’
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
       (HasType @x0 (Tm_type uu___108))
       (HasType @x1 (Tm_type uu___109))
       (HasType @x2 (Tm_type uu___110))
       (HasType @x3 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x1 @x2 uu___109 uu___110))
       (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 uu___108 uu___109))
       (HasType @x5 @x2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(27,4-27,6)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.BigOps.fst(26,10-26,34); use=FStar.BigOps.fst(27,4-27,6)
              (or
               label_2
               ;; def=FStar.BigOps.fst(26,10-26,34); use=FStar.BigOps.fst(27,4-27,6)
               (=
                (FStar.BigOps.map_op_
                 uu___108
                 uu___109
                 uu___110
                 @x0
                 @x1
                 @x2
                 @x3
                 @x4
                 (Prims.Nil uu___108 @x0)
                 @x5)
                @x5)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(27,4-27,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(27,4-27,6)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(27,4-27,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(27,4-27,6)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x7 Term))
          (! (implies
            (HasType @x7 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x6 @x7)))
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

; QUERY ID: (FStar.BigOps.map_op'_nil, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___176 () Universe)
; universe local constant
(declare-fun uu___177 () Universe)
; universe local constant
(declare-fun uu___178 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (c: Type)
;   (op: (_: b -> _: c -> Prims.GTot c))
;   (f: (_: a -> Prims.GTot b))
;   (hd: a)
;   (tl: Prims.list a)
;   (z: c).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.map_op' op f (hd :: tl) z == op (f hd) (FStar.BigOps.map_op' op f tl z) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map_op'_cons’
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
       (HasType @x0 (Tm_type uu___176))
       (HasType @x1 (Tm_type uu___177))
       (HasType @x2 (Tm_type uu___178))
       (HasType @x3 (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x1 @x2 uu___177 uu___178))
       (HasType @x4 (Tm_ghost_arrow_3308f8dd0442925c6fc200fae307debd @x0 @x1 uu___176 uu___177))
       (HasType @x5 @x0)
       (HasType @x6 (Prims.list uu___176 @x0))
       (HasType @x7 @x2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(31,4-31,6)
          (forall ((@x9 Term))
           (! (implies
             (and
              (or label_1 (HasType @x9 Prims.unit))
              ;; def=FStar.BigOps.fst(30,10-30,66); use=FStar.BigOps.fst(31,4-31,6)
              (or
               label_2
               ;; def=FStar.BigOps.fst(30,10-30,66); use=FStar.BigOps.fst(31,4-31,6)
               (=
                (FStar.BigOps.map_op_
                 uu___176
                 uu___177
                 uu___178
                 @x0
                 @x1
                 @x2
                 @x3
                 @x4
                 (Prims.Cons uu___176 @x0 @x5 @x6)
                 @x7)
                (ApplyTT
                 (ApplyTT @x3 (ApplyTT @x4 @x5))
                 (FStar.BigOps.map_op_ uu___176 uu___177 uu___178 @x0 @x1 @x2 @x3 @x4 @x6 @x7)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(31,4-31,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(31,4-31,6)
              (ApplyTT @x8 @x9)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(31,4-31,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(31,4-31,6)
               (ApplyTT @x8 @x9)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x9 Term))
          (! (implies
            (HasType @x9 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x8 @x9)))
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

; QUERY ID: (FStar.BigOps.map_op'_cons, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BigOps.big_and_ (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_and@tok () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; [@@@ strictly_positive]p: prop -> [@@@ strictly_positive]q: prop -> prop
(declare-fun Tm_arrow_ff675e7e03481b1254271b87c64a15e2 () Term)
; kick_partial_app
;;; Fact-ids: Name FStar.BigOps.big_and'; Namespace FStar.BigOps
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.l_and@tok))
  :named @kick_partial_app_b075726243eeb905be2a38368bb95dd6))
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
; interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! ;; def=Prims.fst(172,44-172,89); use=Prims.fst(172,44-172,89)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ff675e7e03481b1254271b87c64a15e2)
     (and
      ;; def=Prims.fst(172,44-172,89); use=Prims.fst(172,44-172,89)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.prop) (HasType @x2 Prims.prop))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(172,44-172,89); use=Prims.fst(172,44-172,89)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.prop) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
    :qid Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
  :named Prims_interpretation_Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
; Equation for FStar.BigOps.big_and'
;;; Fact-ids: Name FStar.BigOps.big_and'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(88,4-88,12); use=FStar.BigOps.fsti(88,4-88,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BigOps.big_and_ @u0 @x1 @x2 @x3)
     (FStar.BigOps.map_op_
      @u0
      U_zero
      U_zero
      @x1
      Prims.prop
      Prims.prop
      Prims.l_and@tok
      @x2
      @x3
      Prims.l_True))
    :pattern ((FStar.BigOps.big_and_ @u0 @x1 @x2 @x3))
    :qid equation_FStar.BigOps.big_and_))
  :named equation_FStar.BigOps.big_and_))
; function token typing
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! ;; def=Prims.fst(172,11-172,16); use=Prims.fst(172,11-172,16)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.l_and@tok Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
     ;; def=Prims.fst(172,11-172,16); use=Prims.fst(172,11-172,16)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.l_and@tok @x1) @x2) (Prims.l_and @x1 @x2))
       :pattern ((Prims.l_and @x1 @x2))
       :qid function_token_typing_Prims.l_and.1)))
    :pattern ((ApplyTT @x0 Prims.l_and@tok))
    :qid function_token_typing_Prims.l_and))
  :named function_token_typing_Prims.l_and))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_ff675e7e03481b1254271b87c64a15e2
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (HasType Tm_arrow_ff675e7e03481b1254271b87c64a15e2 (Tm_type U_zero))
  :named kinding_Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Name-token correspondence
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! ;; def=Prims.fst(172,11-172,16); use=Prims.fst(172,11-172,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.l_and@tok @x0) @x1) (Prims.l_and @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.l_and@tok @x0) @x1))
    :qid token_correspondence_Prims.l_and))
  :named token_correspondence_Prims.l_and))
; free var typing
;;; Fact-ids: Name FStar.BigOps.big_and'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(88,4-88,12); use=FStar.BigOps.fsti(88,4-88,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.BigOps.big_and_ @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.BigOps.big_and_ @u0 @x1 @x2 @x3))
    :qid typing_FStar.BigOps.big_and_))
  :named typing_FStar.BigOps.big_and_))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___73 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BigOps.big_and' f [] == Prims.l_True ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let big_and'_nil’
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
       (HasType @x0 (Tm_type uu___73))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___73)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(35,4-35,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.BigOps.fsti(91,53-91,76); use=FStar.BigOps.fst(35,4-35,6)
              (or
               label_2
               ;; def=FStar.BigOps.fsti(91,53-91,76); use=FStar.BigOps.fst(35,4-35,6)
               (= (FStar.BigOps.big_and_ uu___73 @x0 @x1 (Prims.Nil uu___73 @x0)) Prims.l_True)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(35,4-35,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(35,4-35,6)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(35,4-35,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(35,4-35,6)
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

; QUERY ID: (FStar.BigOps.big_and'_nil, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.memP (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.memP.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_or (Term Term) Term)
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
(declare-fun uu___377 () Universe)
; a : Type (Type)
(declare-fun x_ae374207fe8059fe611ea4001d5dded9_1 () Term)
; binder_x_ae374207fe8059fe611ea4001d5dded9_1
;;; Fact-ids: 
(assert
 (! (HasType x_ae374207fe8059fe611ea4001d5dded9_1 (Tm_type uu___377))
  :named binder_x_ae374207fe8059fe611ea4001d5dded9_1))
; f : _: a -> Prims.prop (_: a -> Prims.prop)
(declare-fun x_dbe8812872a88948e6cc0b9cfab6639b_2 () Term)
; _: a -> prop
(declare-fun Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 (Universe) Term)
; kinding_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(40,26-40,46); use=FStar.BigOps.fst(40,37-40,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
  :named kinding_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(40,26-40,46); use=FStar.BigOps.fst(40,37-40,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u2)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
  :named FStar.BigOps_pre_typing_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
; interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(40,26-40,46); use=FStar.BigOps.fst(40,37-40,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u1))
     (and
      ;; def=FStar.BigOps.fst(40,26-40,46); use=FStar.BigOps.fst(40,37-40,46)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_ae374207fe8059fe611ea4001d5dded9_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.BigOps_interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u1)))
    :qid FStar.BigOps_interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
  :named FStar.BigOps_interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
; binder_x_dbe8812872a88948e6cc0b9cfab6639b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_dbe8812872a88948e6cc0b9cfab6639b_2
   (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 uu___377))
  :named binder_x_dbe8812872a88948e6cc0b9cfab6639b_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_281106dba0f7a9b04e08fc5ca5c4e0ac_3 () Term)
; binder_x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
   (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
  :named binder_x_281106dba0f7a9b04e08fc5ca5c4e0ac_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.BigOps.big_and__forall (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.BigOps.big_and__forall@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (FStar.BigOps.big_and' f l <==> (forall (x: a). FStar.List.Tot.Base.memP x l ==> f x)) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==>
;         (forall (pure_result: Prims.unit).
;             FStar.BigOps.big_and' f [] == Prims.l_True ==>
;             (forall (any_result: Prims.unit). k any_result))) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.BigOps.big_and' f (b :: b) == f b /\ FStar.BigOps.big_and' f b ==>
;                 b << l /\
;                 (forall (any_result: Prims.list a).
;                     b == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         (FStar.BigOps.big_and' f b <==>
;                           (forall (x: a). FStar.List.Tot.Base.memP x b ==> f x)) ==>
;                         k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec big_and'_forall’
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
   ;; def=FStar.BigOps.fst(41,4-43,59); use=FStar.BigOps.fst(41,4-43,59)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(41,4-43,59)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.BigOps.fsti(100,12-100,62); use=FStar.BigOps.fst(41,4-43,59)
           (or
            label_2
            ;; def=FStar.BigOps.fsti(100,12-100,62); use=FStar.BigOps.fst(41,4-43,59)
            (iff
             ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(41,4-43,59)
             (Valid
              ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(41,4-43,59)
              (FStar.BigOps.big_and_
               uu___377
               x_ae374207fe8059fe611ea4001d5dded9_1
               x_dbe8812872a88948e6cc0b9cfab6639b_2
               x_281106dba0f7a9b04e08fc5ca5c4e0ac_3))
             ;; def=FStar.BigOps.fsti(100,31-100,61); use=FStar.BigOps.fst(41,4-43,59)
             (forall ((@x2 Term))
              (! (implies
                (and
                 (HasType @x2 x_ae374207fe8059fe611ea4001d5dded9_1)
                 ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(41,4-43,59)
                 (Valid
                  ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(41,4-43,59)
                  (FStar.List.Tot.Base.memP
                   uu___377
                   x_ae374207fe8059fe611ea4001d5dded9_1
                   @x2
                   x_281106dba0f7a9b04e08fc5ca5c4e0ac_3)))
                ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(41,4-43,59)
                (Valid
                 ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(41,4-43,59)
                 (ApplyTT x_dbe8812872a88948e6cc0b9cfab6639b_2 @x2)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(41,4-43,59)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(41,4-43,59)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(41,4-43,59)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(41,4-43,59)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(41,4-43,59)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(41,4-43,59)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(41,4-43,59)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(41,4-43,59)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(41,4-43,59)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(41,4-43,59)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(41,4-43,59)
         (and
          (implies
           ;; def=FStar.BigOps.fst(40,49-40,50); use=FStar.BigOps.fst(41,10-41,11)
           (and
            ;; def=FStar.BigOps.fst(40,49-40,50); use=FStar.BigOps.fst(41,10-41,11)
            (not
             ;; def=FStar.BigOps.fst(40,49-40,50); use=FStar.BigOps.fst(41,10-41,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___377
               x_ae374207fe8059fe611ea4001d5dded9_1
               x_281106dba0f7a9b04e08fc5ca5c4e0ac_3)))
            ;; def=FStar.BigOps.fst(40,49-40,50); use=FStar.BigOps.fst(41,10-41,11)
            (not
             ;; def=FStar.BigOps.fst(40,49-40,50); use=FStar.BigOps.fst(41,10-41,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___377
               x_ae374207fe8059fe611ea4001d5dded9_1
               x_281106dba0f7a9b04e08fc5ca5c4e0ac_3))))
           label_3)
          (implies
           ;; def=FStar.BigOps.fst(40,49-42,8); use=FStar.BigOps.fst(41,10-42,8)
           (=
            x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
            (Prims.Nil uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(42,12-42,24)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.BigOps.fsti(91,53-91,76); use=FStar.BigOps.fst(42,12-42,24)
               (=
                (FStar.BigOps.big_and_
                 uu___377
                 x_ae374207fe8059fe611ea4001d5dded9_1
                 x_dbe8812872a88948e6cc0b9cfab6639b_2
                 (Prims.Nil uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
                Prims.l_True))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(41,4-43,59)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.BigOps.fst(41,4-43,59)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.BigOps.fst(41,4-43,59)
                  (ApplyTT @x1 @x3)))
                :qid @query.6)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.BigOps.fst(41,4-43,59)
           (not
            ;; def=FStar.BigOps.fst(40,49-40,50); use=FStar.BigOps.fst(41,10-41,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___377
              x_ae374207fe8059fe611ea4001d5dded9_1
              x_281106dba0f7a9b04e08fc5ca5c4e0ac_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(41,4-43,59)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_ae374207fe8059fe611ea4001d5dded9_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(41,4-43,59)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
                  ;; def=FStar.BigOps.fst(40,49-43,12); use=FStar.BigOps.fst(41,10-43,12)
                  (=
                   x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
                   (Prims.Cons uu___377 x_ae374207fe8059fe611ea4001d5dded9_1 @x2 @x3)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(43,16-43,29)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.BigOps.fsti(95,12-95,62); use=FStar.BigOps.fst(43,16-43,29)
                     (=
                      (FStar.BigOps.big_and_
                       uu___377
                       x_ae374207fe8059fe611ea4001d5dded9_1
                       x_dbe8812872a88948e6cc0b9cfab6639b_2
                       (Prims.Cons uu___377 x_ae374207fe8059fe611ea4001d5dded9_1 @x2 @x3))
                      (Prims.l_and
                       (ApplyTT x_dbe8812872a88948e6cc0b9cfab6639b_2 @x2)
                       (FStar.BigOps.big_and_
                        uu___377
                        x_ae374207fe8059fe611ea4001d5dded9_1
                        x_dbe8812872a88948e6cc0b9cfab6639b_2
                        @x3))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(41,4-43,59)
                    (and
                     ;; def=FStar.BigOps.fst(41,4-43,59); use=FStar.BigOps.fst(43,57-43,59)
                     (or
                      label_4
                      ;; def=FStar.BigOps.fst(41,4-43,59); use=FStar.BigOps.fst(43,57-43,59)
                      (Valid
                       ;; def=FStar.BigOps.fst(41,4-43,59); use=FStar.BigOps.fst(43,57-43,59)
                       (Prims.precedes
                        uu___377
                        uu___377
                        (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1)
                        (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1)
                        @x3
                        x_281106dba0f7a9b04e08fc5ca5c4e0ac_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(41,4-43,59)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
                         ;; def=FStar.BigOps.fsti(99,49-99,50); use=FStar.BigOps.fst(41,4-43,59)
                         (= @x3 @x5))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(43,39-43,54)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=FStar.BigOps.fsti(100,12-100,62); use=FStar.BigOps.fst(43,39-43,54)
                            (iff
                             ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(43,39-43,54)
                             (Valid
                              ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(43,39-43,54)
                              (FStar.BigOps.big_and_
                               uu___377
                               x_ae374207fe8059fe611ea4001d5dded9_1
                               x_dbe8812872a88948e6cc0b9cfab6639b_2
                               @x3))
                             ;; def=FStar.BigOps.fsti(100,31-100,61); use=FStar.BigOps.fst(43,39-43,54)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 x_ae374207fe8059fe611ea4001d5dded9_1)
                                 ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(43,39-43,54)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(43,39-43,54)
                                  (FStar.List.Tot.Base.memP
                                   uu___377
                                   x_ae374207fe8059fe611ea4001d5dded9_1
                                   @x7
                                   @x3)))
                                ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(43,39-43,54)
                                (Valid
                                 ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(43,39-43,54)
                                 (ApplyTT x_dbe8812872a88948e6cc0b9cfab6639b_2 @x7)))
                               :qid @query.12))))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(43,39-43,54)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(43,39-43,54)
                            (ApplyTT @x1 @x6)))
                          :qid @query.11)))
                       :qid @query.10))))
                   :qid @query.9)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BigOps.big_and'_forall, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BigOps.big_or_ (Universe Term Term Term) Term)
(declare-fun Prims.l_or@tok () Term)
; kick_partial_app
;;; Fact-ids: Name FStar.BigOps.big_or'; Namespace FStar.BigOps
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.l_or@tok))
  :named @kick_partial_app_bc68f55160436cc7bace85b355e140f7))
; Equation for FStar.BigOps.big_or'
;;; Fact-ids: Name FStar.BigOps.big_or'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(114,4-114,11); use=FStar.BigOps.fsti(114,4-114,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BigOps.big_or_ @u0 @x1 @x2 @x3)
     (FStar.BigOps.map_op_
      @u0
      U_zero
      U_zero
      @x1
      Prims.prop
      Prims.prop
      Prims.l_or@tok
      @x2
      @x3
      Prims.l_False))
    :pattern ((FStar.BigOps.big_or_ @u0 @x1 @x2 @x3))
    :qid equation_FStar.BigOps.big_or_))
  :named equation_FStar.BigOps.big_or_))
; function token typing
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.l_or@tok Tm_arrow_ff675e7e03481b1254271b87c64a15e2))
     ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.l_or@tok @x1) @x2) (Prims.l_or @x1 @x2))
       :pattern ((Prims.l_or @x1 @x2))
       :qid function_token_typing_Prims.l_or.1)))
    :pattern ((ApplyTT @x0 Prims.l_or@tok))
    :qid function_token_typing_Prims.l_or))
  :named function_token_typing_Prims.l_or))
; Name-token correspondence
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.l_or@tok @x0) @x1) (Prims.l_or @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.l_or@tok @x0) @x1))
    :qid token_correspondence_Prims.l_or))
  :named token_correspondence_Prims.l_or))
; free var typing
;;; Fact-ids: Name FStar.BigOps.big_or'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(114,4-114,11); use=FStar.BigOps.fsti(114,4-114,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.BigOps.big_or_ @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.BigOps.big_or_ @u0 @x1 @x2 @x3))
    :qid typing_FStar.BigOps.big_or_))
  :named typing_FStar.BigOps.big_or_))
(push) ;; push{1
; universe local constant
(declare-fun uu___73 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.BigOps.big_or' f [] == Prims.l_False ==> p pure_result) ==>
;     FStar.BigOps.big_or' f [] == Prims.l_False /\
;     (forall (pure_result: Prims.unit). FStar.BigOps.big_or' f [] == Prims.l_False ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let big_or'_nil’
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
       (HasType @x0 (Tm_type uu___73))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___73)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(47,4-47,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.BigOps.fsti(117,52-117,75); use=FStar.BigOps.fst(47,4-47,34)
              (or
               label_2
               ;; def=FStar.BigOps.fsti(117,52-117,75); use=FStar.BigOps.fst(47,4-47,34)
               (= (FStar.BigOps.big_or_ uu___73 @x0 @x1 (Prims.Nil uu___73 @x0)) Prims.l_False)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(47,4-47,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(47,4-47,34)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(47,4-47,34)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(47,4-47,34)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(47,4-47,34)
         (and
          ;; def=FStar.BigOps.fst(47,11-47,34); use=FStar.BigOps.fst(47,11-47,34)
          (or
           label_3
           ;; def=FStar.BigOps.fst(47,11-47,34); use=FStar.BigOps.fst(47,11-47,34)
           (= (FStar.BigOps.big_or_ uu___73 @x0 @x1 (Prims.Nil uu___73 @x0)) Prims.l_False))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(47,4-47,34)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.BigOps.fst(47,11-47,34); use=FStar.BigOps.fst(47,4-47,10)
              (= (FStar.BigOps.big_or_ uu___73 @x0 @x1 (Prims.Nil uu___73 @x0)) Prims.l_False))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(47,4-47,34)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(47,4-47,34)
              (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.BigOps.big_or'_nil, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___125 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> Prims.prop)) (hd: a) (tl: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.big_or' f (hd :: tl) == (f hd \/ FStar.BigOps.big_or' f tl) ==> p pure_result) ==>
;     FStar.BigOps.big_or' f (hd :: tl) == (f hd \/ FStar.BigOps.big_or' f tl) /\
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.big_or' f (hd :: tl) == (f hd \/ FStar.BigOps.big_or' f tl) ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let big_or'_cons’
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
       (HasType @x0 (Tm_type uu___125))
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 uu___125))
       (HasType @x2 @x0)
       (HasType @x3 (Prims.list uu___125 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(50,4-50,59)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.BigOps.fsti(121,12-121,60); use=FStar.BigOps.fst(50,4-50,59)
              (or
               label_2
               ;; def=FStar.BigOps.fsti(121,12-121,60); use=FStar.BigOps.fst(50,4-50,59)
               (=
                (FStar.BigOps.big_or_ uu___125 @x0 @x1 (Prims.Cons uu___125 @x0 @x2 @x3))
                (Prims.l_or (ApplyTT @x1 @x2) (FStar.BigOps.big_or_ uu___125 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(50,4-50,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(50,4-50,59)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(50,4-50,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(50,4-50,59)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(50,4-50,59)
         (and
          ;; def=FStar.BigOps.fst(50,11-50,59); use=FStar.BigOps.fst(50,11-50,59)
          (or
           label_3
           ;; def=FStar.BigOps.fst(50,11-50,59); use=FStar.BigOps.fst(50,11-50,59)
           (=
            (FStar.BigOps.big_or_ uu___125 @x0 @x1 (Prims.Cons uu___125 @x0 @x2 @x3))
            (Prims.l_or (ApplyTT @x1 @x2) (FStar.BigOps.big_or_ uu___125 @x0 @x1 @x3))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(50,4-50,59)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.BigOps.fst(50,11-50,59); use=FStar.BigOps.fst(50,4-50,10)
              (=
               (FStar.BigOps.big_or_ uu___125 @x0 @x1 (Prims.Cons uu___125 @x0 @x2 @x3))
               (Prims.l_or (ApplyTT @x1 @x2) (FStar.BigOps.big_or_ uu___125 @x0 @x1 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(50,4-50,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(50,4-50,59)
              (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.BigOps.big_or'_cons, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___377 () Universe)
; a : Type (Type)
(declare-fun x_ae374207fe8059fe611ea4001d5dded9_1 () Term)
; binder_x_ae374207fe8059fe611ea4001d5dded9_1
;;; Fact-ids: 
(assert
 (! (HasType x_ae374207fe8059fe611ea4001d5dded9_1 (Tm_type uu___377))
  :named binder_x_ae374207fe8059fe611ea4001d5dded9_1))
; f : _: a -> Prims.prop (_: a -> Prims.prop)
(declare-fun x_dbe8812872a88948e6cc0b9cfab6639b_2 () Term)
; _: a -> prop
(declare-fun Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 (Universe) Term)
; kinding_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(52,25-52,45); use=FStar.BigOps.fst(52,36-52,45)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
  :named kinding_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(52,25-52,45); use=FStar.BigOps.fst(52,36-52,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u2)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
  :named FStar.BigOps_pre_typing_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
; interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(52,25-52,45); use=FStar.BigOps.fst(52,36-52,45)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u1))
     (and
      ;; def=FStar.BigOps.fst(52,25-52,45); use=FStar.BigOps.fst(52,36-52,45)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_ae374207fe8059fe611ea4001d5dded9_1)
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.BigOps_interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 @u1)))
    :qid FStar.BigOps_interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
  :named FStar.BigOps_interpretation_Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6))
; binder_x_dbe8812872a88948e6cc0b9cfab6639b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_dbe8812872a88948e6cc0b9cfab6639b_2
   (Tm_arrow_95ef9d74b5a3d105171bb4638b7fafc6 uu___377))
  :named binder_x_dbe8812872a88948e6cc0b9cfab6639b_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_281106dba0f7a9b04e08fc5ca5c4e0ac_3 () Term)
; binder_x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
   (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
  :named binder_x_281106dba0f7a9b04e08fc5ca5c4e0ac_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.BigOps.big_or__exists (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.BigOps.big_or__exists@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (FStar.BigOps.big_or' f l <==> (exists (x: a). FStar.List.Tot.Base.memP x l /\ f x)) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==>
;         (forall (pure_result: Prims.unit).
;             FStar.BigOps.big_or' f [] == Prims.l_False ==>
;             (forall (any_result: Prims.unit). k any_result))) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.BigOps.big_or' f (b :: b) == (f b \/ FStar.BigOps.big_or' f b) ==>
;                 b << l /\
;                 (forall (any_result: Prims.list a).
;                     b == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         (FStar.BigOps.big_or' f b <==>
;                           (exists (x: a). FStar.List.Tot.Base.memP x b /\ f x)) ==>
;                         k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec big_or'_exists’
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
   ;; def=FStar.BigOps.fst(53,4-55,57); use=FStar.BigOps.fst(53,4-55,57)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(53,4-55,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.BigOps.fsti(126,12-126,60); use=FStar.BigOps.fst(53,4-55,57)
           (or
            label_2
            ;; def=FStar.BigOps.fsti(126,12-126,60); use=FStar.BigOps.fst(53,4-55,57)
            (iff
             ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(53,4-55,57)
             (Valid
              ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(53,4-55,57)
              (FStar.BigOps.big_or_
               uu___377
               x_ae374207fe8059fe611ea4001d5dded9_1
               x_dbe8812872a88948e6cc0b9cfab6639b_2
               x_281106dba0f7a9b04e08fc5ca5c4e0ac_3))
             ;; def=FStar.BigOps.fsti(126,30-126,59); use=FStar.BigOps.fst(53,4-55,57)
             (exists ((@x2 Term))
              (! (and
                (HasType @x2 x_ae374207fe8059fe611ea4001d5dded9_1)
                ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(53,4-55,57)
                (Valid
                 ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(53,4-55,57)
                 (FStar.List.Tot.Base.memP
                  uu___377
                  x_ae374207fe8059fe611ea4001d5dded9_1
                  @x2
                  x_281106dba0f7a9b04e08fc5ca5c4e0ac_3))
                ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(53,4-55,57)
                (Valid
                 ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(53,4-55,57)
                 (ApplyTT x_dbe8812872a88948e6cc0b9cfab6639b_2 @x2)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(53,4-55,57)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(53,4-55,57)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(53,4-55,57)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(53,4-55,57)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(53,4-55,57)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(53,4-55,57)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(53,4-55,57)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(53,4-55,57)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(53,4-55,57)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(53,4-55,57)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(53,4-55,57)
         (and
          (implies
           ;; def=FStar.BigOps.fst(52,48-52,49); use=FStar.BigOps.fst(53,10-53,11)
           (and
            ;; def=FStar.BigOps.fst(52,48-52,49); use=FStar.BigOps.fst(53,10-53,11)
            (not
             ;; def=FStar.BigOps.fst(52,48-52,49); use=FStar.BigOps.fst(53,10-53,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___377
               x_ae374207fe8059fe611ea4001d5dded9_1
               x_281106dba0f7a9b04e08fc5ca5c4e0ac_3)))
            ;; def=FStar.BigOps.fst(52,48-52,49); use=FStar.BigOps.fst(53,10-53,11)
            (not
             ;; def=FStar.BigOps.fst(52,48-52,49); use=FStar.BigOps.fst(53,10-53,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___377
               x_ae374207fe8059fe611ea4001d5dded9_1
               x_281106dba0f7a9b04e08fc5ca5c4e0ac_3))))
           label_3)
          (implies
           ;; def=FStar.BigOps.fst(52,48-54,8); use=FStar.BigOps.fst(53,10-54,8)
           (=
            x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
            (Prims.Nil uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(54,12-54,23)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.BigOps.fsti(117,52-117,75); use=FStar.BigOps.fst(54,12-54,23)
               (=
                (FStar.BigOps.big_or_
                 uu___377
                 x_ae374207fe8059fe611ea4001d5dded9_1
                 x_dbe8812872a88948e6cc0b9cfab6639b_2
                 (Prims.Nil uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
                Prims.l_False))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(53,4-55,57)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.BigOps.fst(53,4-55,57)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.BigOps.fst(53,4-55,57)
                  (ApplyTT @x1 @x3)))
                :qid @query.6)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.BigOps.fst(53,4-55,57)
           (not
            ;; def=FStar.BigOps.fst(52,48-52,49); use=FStar.BigOps.fst(53,10-53,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___377
              x_ae374207fe8059fe611ea4001d5dded9_1
              x_281106dba0f7a9b04e08fc5ca5c4e0ac_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(53,4-55,57)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_ae374207fe8059fe611ea4001d5dded9_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(53,4-55,57)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
                  ;; def=FStar.BigOps.fst(52,48-55,12); use=FStar.BigOps.fst(53,10-55,12)
                  (=
                   x_281106dba0f7a9b04e08fc5ca5c4e0ac_3
                   (Prims.Cons uu___377 x_ae374207fe8059fe611ea4001d5dded9_1 @x2 @x3)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(55,16-55,28)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.BigOps.fsti(121,12-121,60); use=FStar.BigOps.fst(55,16-55,28)
                     (=
                      (FStar.BigOps.big_or_
                       uu___377
                       x_ae374207fe8059fe611ea4001d5dded9_1
                       x_dbe8812872a88948e6cc0b9cfab6639b_2
                       (Prims.Cons uu___377 x_ae374207fe8059fe611ea4001d5dded9_1 @x2 @x3))
                      (Prims.l_or
                       (ApplyTT x_dbe8812872a88948e6cc0b9cfab6639b_2 @x2)
                       (FStar.BigOps.big_or_
                        uu___377
                        x_ae374207fe8059fe611ea4001d5dded9_1
                        x_dbe8812872a88948e6cc0b9cfab6639b_2
                        @x3))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(53,4-55,57)
                    (and
                     ;; def=FStar.BigOps.fst(53,4-55,57); use=FStar.BigOps.fst(55,55-55,57)
                     (or
                      label_4
                      ;; def=FStar.BigOps.fst(53,4-55,57); use=FStar.BigOps.fst(55,55-55,57)
                      (Valid
                       ;; def=FStar.BigOps.fst(53,4-55,57); use=FStar.BigOps.fst(55,55-55,57)
                       (Prims.precedes
                        uu___377
                        uu___377
                        (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1)
                        (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1)
                        @x3
                        x_281106dba0f7a9b04e08fc5ca5c4e0ac_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(53,4-55,57)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___377 x_ae374207fe8059fe611ea4001d5dded9_1))
                         ;; def=FStar.BigOps.fsti(125,48-125,49); use=FStar.BigOps.fst(53,4-55,57)
                         (= @x3 @x5))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(55,38-55,52)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=FStar.BigOps.fsti(126,12-126,60); use=FStar.BigOps.fst(55,38-55,52)
                            (iff
                             ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(55,38-55,52)
                             (Valid
                              ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(55,38-55,52)
                              (FStar.BigOps.big_or_
                               uu___377
                               x_ae374207fe8059fe611ea4001d5dded9_1
                               x_dbe8812872a88948e6cc0b9cfab6639b_2
                               @x3))
                             ;; def=FStar.BigOps.fsti(126,30-126,59); use=FStar.BigOps.fst(55,38-55,52)
                             (exists ((@x7 Term))
                              (! (and
                                (HasType @x7 x_ae374207fe8059fe611ea4001d5dded9_1)
                                ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(55,38-55,52)
                                (Valid
                                 ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(55,38-55,52)
                                 (FStar.List.Tot.Base.memP
                                  uu___377
                                  x_ae374207fe8059fe611ea4001d5dded9_1
                                  @x7
                                  @x3))
                                ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(55,38-55,52)
                                (Valid
                                 ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(55,38-55,52)
                                 (ApplyTT x_dbe8812872a88948e6cc0b9cfab6639b_2 @x7)))
                               :qid @query.12))))
                           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(55,38-55,52)
                           (Valid
                            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(55,38-55,52)
                            (ApplyTT @x1 @x6)))
                          :qid @query.11)))
                       :qid @query.10))))
                   :qid @query.9)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BigOps.big_or'_exists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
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
; kinding_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right_gtot; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(201,26-201,37); use=FStar.List.Tot.Base.fst(201,58-201,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType
     (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x0 @x1 @u2 @u3)
     (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType
       (Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3 @x0 @x1 @u2 @u3)
       (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
  :named kinding_Tm_ghost_arrow_990bae13c5f4eae3dfc406e3dce7dce3))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___426 () Universe)
; universe local constant
(declare-fun uu___425 () Universe)
; a : Type (Type)
(declare-fun x_5ee953440c8f66d292f6f11d79146b00_2 () Term)
; binder_x_5ee953440c8f66d292f6f11d79146b00_2
;;; Fact-ids: 
(assert
 (! (HasType x_5ee953440c8f66d292f6f11d79146b00_2 (Tm_type uu___426))
  :named binder_x_5ee953440c8f66d292f6f11d79146b00_2))
; b : Type (Type)
(declare-fun x_e8dfd93bd5eb941c91a1ca70895921cc_3 () Term)
; binder_x_e8dfd93bd5eb941c91a1ca70895921cc_3
;;; Fact-ids: 
(assert
 (! (HasType x_e8dfd93bd5eb941c91a1ca70895921cc_3 (Tm_type uu___425))
  :named binder_x_e8dfd93bd5eb941c91a1ca70895921cc_3))
; op : _: b -> _: b -> Prims.GTot b (_: b -> _: b -> Prims.GTot b)
(declare-fun x_d7158dab2673a6a1533b3bef9781000e_4 () Term)
; _: b -> _: b -> Prims.GTot b
(declare-fun Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac (Universe) Term)
; kinding_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@u0 Universe))
   (! (HasType (Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac @u0) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac))
  :named kinding_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac @u2)))
    :qid FStar.BigOps_pre_typing_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac))
  :named FStar.BigOps_pre_typing_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac))
; interpretation_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac @u1))
     (and
      ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_e8dfd93bd5eb941c91a1ca70895921cc_3)
          (HasType @x3 x_e8dfd93bd5eb941c91a1ca70895921cc_3))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) x_e8dfd93bd5eb941c91a1ca70895921cc_3))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac @u1)))
    :qid FStar.BigOps_interpretation_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac))
  :named FStar.BigOps_interpretation_Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac))
; binder_x_d7158dab2673a6a1533b3bef9781000e_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_d7158dab2673a6a1533b3bef9781000e_4
   (Tm_ghost_arrow_10914f3fd879085f00bd000e67bb33ac uu___425))
  :named binder_x_d7158dab2673a6a1533b3bef9781000e_4))
; f : _: a -> _: a -> b (_: a -> _: a -> b)
(declare-fun x_63d76bd51f12cbba0a404fef3482ca06_5 () Term)
; _: a -> _: a -> b
(declare-fun Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c (Universe Universe) Term)
; kinding_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c))
  :named kinding_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c @u2 @u3)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c))
  :named FStar.BigOps_pre_typing_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c))
; interpretation_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c @u1 @u2))
     (and
      ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_5ee953440c8f66d292f6f11d79146b00_2)
          (HasType @x4 x_5ee953440c8f66d292f6f11d79146b00_2))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) x_e8dfd93bd5eb941c91a1ca70895921cc_3))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.BigOps_interpretation_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_5ee953440c8f66d292f6f11d79146b00_2) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.BigOps_interpretation_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c @u1 @u2)))
    :qid FStar.BigOps_interpretation_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c))
  :named FStar.BigOps_interpretation_Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c))
; binder_x_63d76bd51f12cbba0a404fef3482ca06_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_63d76bd51f12cbba0a404fef3482ca06_5
   (Tm_arrow_e4ba58b1ce74ca7a27ea6c7d2a96c24c uu___426 uu___425))
  :named binder_x_63d76bd51f12cbba0a404fef3482ca06_5))
; l : Prims.list a (Prims.list a)
(declare-fun x_b8f33290a3f70b115bc352dacc90e485_6 () Term)
; binder_x_b8f33290a3f70b115bc352dacc90e485_6
;;; Fact-ids: 
(assert
 (! (HasType
   x_b8f33290a3f70b115bc352dacc90e485_6
   (Prims.list uu___426 x_5ee953440c8f66d292f6f11d79146b00_2))
  :named binder_x_b8f33290a3f70b115bc352dacc90e485_6))
; z : b (b)
(declare-fun x_bb621da3fd27e31d44d98372af4e104b_7 () Term)
; binder_x_bb621da3fd27e31d44d98372af4e104b_7
;;; Fact-ids: 
(assert
 (! (HasType x_bb621da3fd27e31d44d98372af4e104b_7 x_e8dfd93bd5eb941c91a1ca70895921cc_3)
  :named binder_x_bb621da3fd27e31d44d98372af4e104b_7))
; _: b -> _: b -> Prims.GTot b
(declare-fun Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 (Term Universe) Term)
; kinding_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
  :named kinding_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x2 @u3)))
    :qid FStar.BigOps_pre_typing_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
  :named FStar.BigOps_pre_typing_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
; interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x1 @u2))
     (and
      ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x1 @u2)))
    :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
  :named FStar.BigOps_interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
; _: a -> _: a -> b
(declare-fun Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 (Term Term Universe Universe) Term)
; kinding_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
  :named kinding_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x2 @x3 @u4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x2 @x3 @u4 @u5)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
  :named FStar.BigOps_pre_typing_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
; interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x1 @x2 @u3 @u4)))
    :qid FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
  :named FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
(declare-fun Tm_refine_1c491c43cc506a4c10af8c8d062f423a (Universe Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(158,72-161,70)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_1c491c43cc506a4c10af8c8d062f423a))
  :named refinement_kinding_Tm_refine_1c491c43cc506a4c10af8c8d062f423a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(158,72-161,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u2 @u3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(158,72-161,70)
      ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(158,72-161,70)
      (or
       ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(159,2-161,70)
       (Valid
        ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(159,2-161,70)
        (Prims.precedes
         @u2
         @u2
         (Prims.list @u2 @x4)
         (Prims.list @u2 x_5ee953440c8f66d292f6f11d79146b00_2)
         @x5
         x_b8f33290a3f70b115bc352dacc90e485_6))
       ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(158,72-161,70)
       (and
        ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(158,72-158,73)
        (Valid
         ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(158,72-158,73)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Prims.list @u2 @x4)
          (Prims.list @u2 x_5ee953440c8f66d292f6f11d79146b00_2)
          @x5
          x_b8f33290a3f70b115bc352dacc90e485_6))
        ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(159,2-161,70)
        (Valid
         ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(159,2-161,70)
         (Prims.precedes
          @u3
          @u3
          @x6
          x_e8dfd93bd5eb941c91a1ca70895921cc_3
          @x1
          x_bb621da3fd27e31d44d98372af4e104b_7))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u2 @u3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_1c491c43cc506a4c10af8c8d062f423a))
  :named refinement_interpretation_Tm_refine_1c491c43cc506a4c10af8c8d062f423a))
; haseq for Tm_refine_1c491c43cc506a4c10af8c8d062f423a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(158,72-161,70)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u0 @u1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u1 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u0 @u1 @x2 @x3 @x4))))
    :qid haseqTm_refine_1c491c43cc506a4c10af8c8d062f423a))
  :named haseqTm_refine_1c491c43cc506a4c10af8c8d062f423a))
(declare-fun FStar.BigOps.pairwise_op_ (Universe Universe Term Term Term Term Term Term) Term)



; op: (_: b -> _: b -> Prims.GTot b) ->     f: (_: a -> _: a -> b) ->     l: list a ->     z: b{l << l \/ l === l /\ z << z}   -> Prims.GTot b
(declare-fun Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 (Universe Universe) Term)
; kinding_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467))
  :named kinding_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 @u2 @u3)))
    :qid FStar.BigOps_pre_typing_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467))
  :named FStar.BigOps_pre_typing_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467))
; interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 @u1 @u2))
     (and
      ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x4 @u2))
          (HasType @x6 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x3 @x4 @u1 @u2))
          (HasType @x7 (Prims.list @u1 @x3))
          (HasType @x8 (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u1 @u2 @x3 @x7 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
          @x4))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467.2))
      ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467.3))
      ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x4 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467.4))
      ;; def=FStar.BigOps.fsti(158,22-161,70); use=FStar.BigOps.fsti(158,33-161,70)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x4 @u2))
          (HasType @x6 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x3 @x4 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467.5))))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 @u1 @u2)))
    :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467))
  :named FStar.BigOps_interpretation_Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467))
(declare-fun FStar.BigOps.pairwise_op_@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.BigOps.pairwise_op_@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6)
        @x7)
       (FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.BigOps.pairwise_op_@tok @u0 @u1) @x2) @x3) @x4)
           @x5)
          @x6)
         @x7))
      :pattern ((FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.BigOps.pairwise_op_.1))
    :pattern ((FStar.BigOps.pairwise_op_@tok @u0 @u1))
    :qid token_correspondence_FStar.BigOps.pairwise_op_))
  :named token_correspondence_FStar.BigOps.pairwise_op_))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.BigOps.pairwise_op_@tok @u0 @u1)
     (Tm_ghost_arrow_e407c22036fe006c5c661c380ffdf467 @u0 @u1))
    :pattern ((FStar.BigOps.pairwise_op_@tok @u0 @u1))
    :qid function_token_typing_FStar.BigOps.pairwise_op_))
  :named function_token_typing_FStar.BigOps.pairwise_op_))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x3 @u1))
      (HasType @x5 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x2 @x3 @u0 @u1))
      (HasType @x6 (Prims.list @u0 @x2))
      (HasType @x7 (Tm_refine_1c491c43cc506a4c10af8c8d062f423a @u0 @u1 @x2 @x6 @x3)))
     (HasType (FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7) @x3))
    :pattern ((FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.BigOps.pairwise_op_))
  :named typing_FStar.BigOps.pairwise_op_))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post b).
;   (forall (x: b). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     (forall (b: a) (b: Prims.list a).
;         l == b :: b ==>
;         (forall (any_result: b).
;             FStar.BigOps.map_op' op (f b) b z == any_result ==> b << l \/ b === l /\ z << z)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pairwise_op'’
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
       (HasType @x0 (Prims.pure_post uu___425 x_e8dfd93bd5eb941c91a1ca70895921cc_3))
       ;; def=Prims.fst(368,29-368,90); use=FStar.BigOps.fsti(159,2-161,70)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fsti(159,2-161,70)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fsti(159,2-161,70)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fsti(159,2-161,70)
      (and
       (implies
        ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(159,8-159,9)
        (and
         ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(159,8-159,9)
         (not
          ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(159,8-159,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___426
            x_5ee953440c8f66d292f6f11d79146b00_2
            x_b8f33290a3f70b115bc352dacc90e485_6)))
         ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(159,8-159,9)
         (not
          ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(159,8-159,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            uu___426
            x_5ee953440c8f66d292f6f11d79146b00_2
            x_b8f33290a3f70b115bc352dacc90e485_6))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.BigOps.fsti(159,2-161,70)
        (not
         ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(159,8-159,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           uu___426
           x_5ee953440c8f66d292f6f11d79146b00_2
           x_b8f33290a3f70b115bc352dacc90e485_6)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fsti(159,2-161,70)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_5ee953440c8f66d292f6f11d79146b00_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fsti(159,2-161,70)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list uu___426 x_5ee953440c8f66d292f6f11d79146b00_2))
               ;; def=FStar.BigOps.fsti(158,72-161,12); use=FStar.BigOps.fsti(159,8-161,12)
               (=
                x_b8f33290a3f70b115bc352dacc90e485_6
                (Prims.Cons uu___426 x_5ee953440c8f66d292f6f11d79146b00_2 @x1 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fsti(159,2-161,70)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 x_e8dfd93bd5eb941c91a1ca70895921cc_3)
                  ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(159,2-161,70)
                  (=
                   (FStar.BigOps.map_op_
                    uu___426
                    uu___425
                    uu___425
                    x_5ee953440c8f66d292f6f11d79146b00_2
                    x_e8dfd93bd5eb941c91a1ca70895921cc_3
                    x_e8dfd93bd5eb941c91a1ca70895921cc_3
                    x_d7158dab2673a6a1533b3bef9781000e_4
                    (ApplyTT x_63d76bd51f12cbba0a404fef3482ca06_5 @x1)
                    @x2
                    x_bb621da3fd27e31d44d98372af4e104b_7)
                   @x3))
                 ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(161,68-161,69)
                 (or
                  label_2
                  ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(161,68-161,69)
                  (Valid
                   ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(161,68-161,69)
                   (Prims.precedes
                    uu___426
                    uu___426
                    (Prims.list uu___426 x_5ee953440c8f66d292f6f11d79146b00_2)
                    (Prims.list uu___426 x_5ee953440c8f66d292f6f11d79146b00_2)
                    @x2
                    x_b8f33290a3f70b115bc352dacc90e485_6))
                  ;; def=FStar.BigOps.fsti(158,72-161,70); use=FStar.BigOps.fsti(161,68-161,69)
                  (and
                   ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(161,68-161,69)
                   (Valid
                    ;; def=FStar.BigOps.fsti(158,72-158,73); use=FStar.BigOps.fsti(161,68-161,69)
                    (Prims.op_Equals_Equals_Equals
                     uu___426
                     (Prims.list uu___426 x_5ee953440c8f66d292f6f11d79146b00_2)
                     (Prims.list uu___426 x_5ee953440c8f66d292f6f11d79146b00_2)
                     @x2
                     x_b8f33290a3f70b115bc352dacc90e485_6))
                   ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(161,68-161,69)
                   (Valid
                    ;; def=FStar.BigOps.fsti(159,2-161,70); use=FStar.BigOps.fsti(161,68-161,69)
                    (Prims.precedes
                     uu___425
                     uu___425
                     x_e8dfd93bd5eb941c91a1ca70895921cc_3
                     x_e8dfd93bd5eb941c91a1ca70895921cc_3
                     x_bb621da3fd27e31d44d98372af4e104b_7
                     x_bb621da3fd27e31d44d98372af4e104b_7)))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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

; QUERY ID: (FStar.BigOps.pairwise_op', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BigOps.pairwise_and_ (Universe Term Term Term) Term)
(declare-fun FStar.BigOps.pairwise_op_ (Universe Universe Term Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.BigOps.pairwise_op_.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term Term Term)
 Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> _: a -> b
(declare-fun Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 (Term Term Universe Universe) Term)
; _: b -> _: b -> Prims.GTot b
(declare-fun Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 (Term Universe) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (FStar.BigOps.pairwise_op_.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :pattern ((FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_correspondence_FStar.BigOps.pairwise_op_.fuel_instrumented))
  :named @fuel_correspondence_FStar.BigOps.pairwise_op_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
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
   (! (=
     (FStar.BigOps.pairwise_op_.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (FStar.BigOps.pairwise_op_.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :pattern
     ((FStar.BigOps.pairwise_op_.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid @fuel_irrelevance_FStar.BigOps.pairwise_op_.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BigOps.pairwise_op_.fuel_instrumented))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,16-164,44); use=FStar.BigOps.fsti(164,30-164,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.BigOps.fsti(164,16-164,44); use=FStar.BigOps.fsti(164,30-164,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.BigOps_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fsti(164,16-164,44); use=FStar.BigOps.fsti(164,30-164,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.BigOps_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.BigOps_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.BigOps_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fsti(158,22-158,26); use=FStar.BigOps.fsti(158,57-158,68)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x1 @x2 @u3 @u4)))
    :qid FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
  :named FStar.BigOps_interpretation_Tm_arrow_f36f5510bfde73abc39967ed5dba7b37))
; interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x1 @u2))
     (and
      ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x1 @u2)))
    :qid FStar.BigOps_interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
  :named FStar.BigOps_interpretation_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
; Equation for FStar.BigOps.pairwise_and'
;;; Fact-ids: Name FStar.BigOps.pairwise_and'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(179,4-179,17); use=FStar.BigOps.fsti(179,4-179,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BigOps.pairwise_and_ @u0 @x1 @x2 @x3)
     (FStar.BigOps.pairwise_op_ @u0 U_zero @x1 Prims.prop Prims.l_and@tok @x2 @x3 Prims.l_True))
    :pattern ((FStar.BigOps.pairwise_and_ @u0 @x1 @x2 @x3))
    :qid equation_FStar.BigOps.pairwise_and_))
  :named equation_FStar.BigOps.pairwise_and_))
; Equation for fuel-instrumented recursive function: FStar.BigOps.pairwise_op'
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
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
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x4 @u2))
      (HasType @x6 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x3 @x4 @u1 @u2))
      (HasType @x7 (Prims.list @u1 @x3))
      (HasType @x8 @x4))
     (=
      (FStar.BigOps.pairwise_op_.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (let ((@lb9 @x7))
       (ite
        (is-Prims.Nil @lb9)
        @x8
        (ite
         (is-Prims.Cons @lb9)
         (ApplyTT
          (ApplyTT
           @x5
           (FStar.BigOps.map_op_
            @u1
            @u2
            @u2
            @x3
            @x4
            @x4
            @x5
            (ApplyTT @x6 (Prims.Cons_@hd @lb9))
            (Prims.Cons_@tl @lb9)
            @x8))
          (FStar.BigOps.pairwise_op_.fuel_instrumented
           @u0
           @u1
           @u2
           @x3
           @x4
           @x5
           @x6
           (Prims.Cons_@tl @lb9)
           @x8))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.BigOps.pairwise_op_.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid equation_with_fuel_FStar.BigOps.pairwise_op_.fuel_instrumented))
  :named equation_with_fuel_FStar.BigOps.pairwise_op_.fuel_instrumented))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,16-164,44); use=FStar.BigOps.fsti(164,30-164,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,25-158,26); use=FStar.BigOps.fsti(158,33-158,49)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
  :named kinding_Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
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
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x4 @u2))
      (HasType @x6 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x3 @x4 @u1 @u2))
      (HasType @x7 (Prims.list @u1 @x3))
      (HasType @x8 @x4))
     (HasType (FStar.BigOps.pairwise_op_.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8) @x4))
    :pattern ((FStar.BigOps.pairwise_op_.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid token_correspondence_FStar.BigOps.pairwise_op_.fuel_instrumented))
  :named token_correspondence_FStar.BigOps.pairwise_op_.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BigOps.pairwise_and'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(179,4-179,17); use=FStar.BigOps.fsti(179,4-179,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.BigOps.pairwise_and_ @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.BigOps.pairwise_and_ @u0 @x1 @x2 @x3))
    :qid typing_FStar.BigOps.pairwise_and_))
  :named typing_FStar.BigOps.pairwise_and_))
; free var typing
;;; Fact-ids: Name FStar.BigOps.pairwise_op'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(158,8-158,20); use=FStar.BigOps.fsti(158,8-158,20)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_ghost_arrow_e8c154eb105ea5f528424cddea79df84 @x3 @u1))
      (HasType @x5 (Tm_arrow_f36f5510bfde73abc39967ed5dba7b37 @x2 @x3 @u0 @u1))
      (HasType @x6 (Prims.list @u0 @x2))
      (HasType @x7 @x3))
     (HasType (FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7) @x3))
    :pattern ((FStar.BigOps.pairwise_op_ @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.BigOps.pairwise_op_))
  :named typing_FStar.BigOps.pairwise_op_))
(push) ;; push{1
; universe local constant
(declare-fun uu___80 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> _: a -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.pairwise_and' f [] == Prims.l_True ==> p pure_result) ==>
;     FStar.BigOps.pairwise_and' f [] == Prims.l_True /\
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.pairwise_and' f [] == Prims.l_True ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pairwise_and'_nil’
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
       (HasType @x0 (Tm_type uu___80))
       (HasType @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 uu___80)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(59,4-59,39)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.BigOps.fsti(182,63-182,91); use=FStar.BigOps.fst(59,4-59,39)
              (or
               label_2
               ;; def=FStar.BigOps.fsti(182,63-182,91); use=FStar.BigOps.fst(59,4-59,39)
               (= (FStar.BigOps.pairwise_and_ uu___80 @x0 @x1 (Prims.Nil uu___80 @x0)) Prims.l_True)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(59,4-59,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(59,4-59,39)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(59,4-59,39)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(59,4-59,39)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(59,4-59,39)
         (and
          ;; def=FStar.BigOps.fst(59,11-59,39); use=FStar.BigOps.fst(59,11-59,39)
          (or
           label_3
           ;; def=FStar.BigOps.fst(59,11-59,39); use=FStar.BigOps.fst(59,11-59,39)
           (= (FStar.BigOps.pairwise_and_ uu___80 @x0 @x1 (Prims.Nil uu___80 @x0)) Prims.l_True))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(59,4-59,39)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.BigOps.fst(59,11-59,39); use=FStar.BigOps.fst(59,4-59,10)
              (= (FStar.BigOps.pairwise_and_ uu___80 @x0 @x1 (Prims.Nil uu___80 @x0)) Prims.l_True))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(59,4-59,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(59,4-59,39)
              (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.BigOps.pairwise_and'_nil, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___129 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> _: a -> Prims.prop)) (l: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.unit).
;     (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pairwise_and'_prop’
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
       (HasType @x0 (Tm_type uu___129))
       (HasType @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 uu___129))
       (HasType @x2 (Prims.list uu___129 @x0)))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,29-368,90); use=FStar.BigOps.fst(66,4-68,42)
          (forall ((@x4 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(66,4-68,42)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(66,4-68,42)
             (ApplyTT @x3 @x4))
            :pattern ((ApplyTT @x3 @x4))
            :qid @query.2))
          ;; def=FStar.BigOps.fst(65,53-65,54); use=FStar.BigOps.fst(66,10-66,11)
          (not
           ;; def=FStar.BigOps.fst(65,53-65,54); use=FStar.BigOps.fst(66,10-66,11)
           (BoxBool_proj_0 (Prims.uu___is_Nil uu___129 @x0 @x2)))
          ;; def=FStar.BigOps.fst(65,53-65,54); use=FStar.BigOps.fst(66,10-66,11)
          (not
           ;; def=FStar.BigOps.fst(65,53-65,54); use=FStar.BigOps.fst(66,10-66,11)
           (BoxBool_proj_0 (Prims.uu___is_Cons uu___129 @x0 @x2))))
         label_1)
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

; QUERY ID: (FStar.BigOps.pairwise_and'_prop, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BigOps.reflexive (Universe Term Term) Term)
(declare-fun FStar.BigOps.symmetric (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_179cc24cf3a868d90518f049e17cc69e (Term Universe Term Term) Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 (Term Universe Term) Term)
; Equation for FStar.BigOps.reflexive
;;; Fact-ids: Name FStar.BigOps.reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(167,4-167,13); use=FStar.BigOps.fsti(167,4-167,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BigOps.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.BigOps.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.BigOps.reflexive))
  :named defn_equation_FStar.BigOps.reflexive))
; Equation for FStar.BigOps.symmetric
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,4-164,13); use=FStar.BigOps.fsti(164,4-164,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BigOps.symmetric @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 @x1 @u0 @x2)))
    :pattern ((FStar.BigOps.symmetric @u0 @x1 @x2))
    :qid defn_equation_FStar.BigOps.symmetric))
  :named defn_equation_FStar.BigOps.symmetric))
; Equation for FStar.BigOps.reflexive
;;; Fact-ids: Name FStar.BigOps.reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(167,4-167,13); use=FStar.BigOps.fsti(167,4-167,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.BigOps.reflexive @u0 @x1 @x2))
     ;; def=FStar.BigOps.fsti(167,49-167,64); use=FStar.BigOps.fsti(167,49-167,64)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.BigOps.fsti(167,59-167,64); use=FStar.BigOps.fsti(167,59-167,64)
        (Valid
         ;; def=FStar.BigOps.fsti(167,59-167,64); use=FStar.BigOps.fsti(167,59-167,64)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.BigOps.reflexive.1)))
    :pattern ((FStar.BigOps.reflexive @u0 @x1 @x2))
    :qid equation_FStar.BigOps.reflexive))
  :named equation_FStar.BigOps.reflexive))
; Equation for FStar.BigOps.symmetric
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,4-164,13); use=FStar.BigOps.fsti(164,4-164,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.BigOps.symmetric @u0 @x1 @x2))
     ;; def=FStar.BigOps.fsti(164,49-164,77); use=FStar.BigOps.fsti(164,49-164,77)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.BigOps.fsti(164,61-164,77); use=FStar.BigOps.fsti(164,61-164,77)
        (iff
         ;; def=FStar.BigOps.fsti(164,61-164,66); use=FStar.BigOps.fsti(164,61-164,66)
         (Valid
          ;; def=FStar.BigOps.fsti(164,61-164,66); use=FStar.BigOps.fsti(164,61-164,66)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.BigOps.fsti(164,72-164,77); use=FStar.BigOps.fsti(164,72-164,77)
         (Valid
          ;; def=FStar.BigOps.fsti(164,72-164,77); use=FStar.BigOps.fsti(164,72-164,77)
          (ApplyTT (ApplyTT @x2 @x4) @x3))))
       :qid equation_FStar.BigOps.symmetric.1)))
    :pattern ((FStar.BigOps.symmetric @u0 @x1 @x2))
    :qid equation_FStar.BigOps.symmetric))
  :named equation_FStar.BigOps.symmetric))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
; interpretation_Tm_abs_179cc24cf3a868d90518f049e17cc69e
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,58-164,77); use=FStar.BigOps.fsti(164,58-164,77)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_179cc24cf3a868d90518f049e17cc69e @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff (ApplyTT (ApplyTT @x3 @x4) @x0) (ApplyTT (ApplyTT @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_179cc24cf3a868d90518f049e17cc69e @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_179cc24cf3a868d90518f049e17cc69e))
  :named interpretation_Tm_abs_179cc24cf3a868d90518f049e17cc69e))
; interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.BigOps.reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(167,49-167,64); use=FStar.BigOps.fsti(167,49-167,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; interpretation_Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,58-164,77); use=FStar.BigOps.fsti(164,58-164,77)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_179cc24cf3a868d90518f049e17cc69e @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13))
  :named interpretation_Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13))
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
;;; Fact-ids: Name FStar.BigOps.reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(167,49-167,64); use=FStar.BigOps.fsti(167,49-167,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
     ;; def=FStar.BigOps.fsti(167,49-167,64); use=FStar.BigOps.fsti(167,49-167,64)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.BigOps.fsti(167,59-167,64); use=FStar.BigOps.fsti(167,59-167,64)
        (Valid
         ;; def=FStar.BigOps.fsti(167,59-167,64); use=FStar.BigOps.fsti(167,59-167,64)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2))))
    :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
  :named l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,49-164,77); use=FStar.BigOps.fsti(164,49-164,77)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 @x1 @u0 @x2)))
     ;; def=FStar.BigOps.fsti(164,49-164,77); use=FStar.BigOps.fsti(164,49-164,77)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.BigOps.fsti(164,61-164,77); use=FStar.BigOps.fsti(164,61-164,77)
        (iff
         ;; def=FStar.BigOps.fsti(164,61-164,66); use=FStar.BigOps.fsti(164,61-164,66)
         (Valid
          ;; def=FStar.BigOps.fsti(164,61-164,66); use=FStar.BigOps.fsti(164,61-164,66)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.BigOps.fsti(164,72-164,77); use=FStar.BigOps.fsti(164,72-164,77)
         (Valid
          ;; def=FStar.BigOps.fsti(164,72-164,77); use=FStar.BigOps.fsti(164,72-164,77)
          (ApplyTT (ApplyTT @x2 @x4) @x3))))
       :qid l_quant_interp_6333ebea5b16abe809a56075616abda8.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 @x1 @u0 @x2))))
    :qid l_quant_interp_6333ebea5b16abe809a56075616abda8))
  :named l_quant_interp_6333ebea5b16abe809a56075616abda8))
; free var typing
;;; Fact-ids: Name FStar.BigOps.reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(167,4-167,13); use=FStar.BigOps.fsti(167,4-167,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
     (HasType (FStar.BigOps.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.BigOps.reflexive @u0 @x1 @x2))
    :qid typing_FStar.BigOps.reflexive))
  :named typing_FStar.BigOps.reflexive))
; free var typing
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,4-164,13); use=FStar.BigOps.fsti(164,4-164,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
     (HasType (FStar.BigOps.symmetric @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.BigOps.symmetric @u0 @x1 @x2))
    :qid typing_FStar.BigOps.symmetric))
  :named typing_FStar.BigOps.symmetric))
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
; typing_Tm_abs_179cc24cf3a868d90518f049e17cc69e
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,58-164,77); use=FStar.BigOps.fsti(164,58-164,77)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_179cc24cf3a868d90518f049e17cc69e @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_179cc24cf3a868d90518f049e17cc69e @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_179cc24cf3a868d90518f049e17cc69e))
  :named typing_Tm_abs_179cc24cf3a868d90518f049e17cc69e))
; typing_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.BigOps.reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(167,49-167,64); use=FStar.BigOps.fsti(167,49-167,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2))
    :qid typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; typing_Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13
;;; Fact-ids: Name FStar.BigOps.symmetric; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(164,58-164,77); use=FStar.BigOps.fsti(164,58-164,77)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13 @x0 @u1 @x2))
    :qid typing_Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13))
  :named typing_Tm_abs_f6c94aac27a7eb4b2d11ee6339237c13))
(push) ;; push{1
; universe local constant
(declare-fun uu___523 () Universe)
; a : Type (Type)
(declare-fun x_1df73c8043d65092ff6c7956162b704a_1 () Term)
; binder_x_1df73c8043d65092ff6c7956162b704a_1
;;; Fact-ids: 
(assert
 (! (HasType x_1df73c8043d65092ff6c7956162b704a_1 (Tm_type uu___523))
  :named binder_x_1df73c8043d65092ff6c7956162b704a_1))
; f : _: a -> _: a -> Prims.prop (_: a -> _: a -> Prims.prop)
(declare-fun x_17d911a16004bef8105d8ed03513982d_2 () Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 (Universe) Term)
; kinding_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(80,31-80,57); use=FStar.BigOps.fst(80,43-80,57)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
  :named kinding_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(80,31-80,57); use=FStar.BigOps.fst(80,43-80,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u2)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
  :named FStar.BigOps_pre_typing_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
; interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(80,31-80,57); use=FStar.BigOps.fst(80,43-80,57)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u1))
     (and
      ;; def=FStar.BigOps.fst(80,31-80,57); use=FStar.BigOps.fst(80,43-80,57)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1)
          (HasType @x3 x_1df73c8043d65092ff6c7956162b704a_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fst(80,31-80,57); use=FStar.BigOps.fst(80,43-80,57)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u1)))
    :qid FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
  :named FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
; binder_x_17d911a16004bef8105d8ed03513982d_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_17d911a16004bef8105d8ed03513982d_2
   (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 uu___523))
  :named binder_x_17d911a16004bef8105d8ed03513982d_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_58fd26403d5f1d8aa429226dab62bc6a_3 () Term)
; binder_x_58fd26403d5f1d8aa429226dab62bc6a_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_58fd26403d5f1d8aa429226dab62bc6a_3
   (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
  :named binder_x_58fd26403d5f1d8aa429226dab62bc6a_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.BigOps.pairwise_and__forall (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.BigOps.pairwise_and__forall@tok (Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.BigOps.symmetric f /\ FStar.BigOps.reflexive f /\
;   (forall (pure_result: Prims.unit).
;       (FStar.BigOps.pairwise_and' f l <==>
;         (forall (x: a) (y: a).
;             FStar.List.Tot.Base.memP x l /\ FStar.List.Tot.Base.memP y l ==> f x y)) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==>
;         (forall (pure_result: Prims.unit).
;             FStar.BigOps.pairwise_and' f [] == Prims.l_True ==> k pure_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.BigOps.pairwise_and' f (b :: b) ==
;                 FStar.BigOps.big_and' (f b) b /\ FStar.BigOps.pairwise_and' f b ==>
;                 b << l /\
;                 (forall (any_result: Prims.list a).
;                     b == any_result ==>
;                     FStar.BigOps.symmetric f /\ FStar.BigOps.reflexive f /\
;                     (forall (pure_result: Prims.unit).
;                         (FStar.BigOps.pairwise_and' f b <==>
;                           (forall (x: a) (y: a).
;                               FStar.List.Tot.Base.memP x b /\ FStar.List.Tot.Base.memP y b ==> f x y
;                           )) ==>
;                         (forall (pure_result: Prims.unit).
;                             (FStar.BigOps.big_and' (f b) b <==>
;                               (forall (x: a). FStar.List.Tot.Base.memP x b ==> f b x)) ==>
;                             k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pairwise_and'_forall’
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
   ;; def=FStar.BigOps.fst(81,4-86,31); use=FStar.BigOps.fst(81,4-86,31)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.BigOps.fsti(191,22-191,33); use=FStar.BigOps.fst(81,4-86,31)
       (Valid
        ;; def=FStar.BigOps.fsti(191,22-191,33); use=FStar.BigOps.fst(81,4-86,31)
        (FStar.BigOps.symmetric
         uu___523
         x_1df73c8043d65092ff6c7956162b704a_1
         x_17d911a16004bef8105d8ed03513982d_2))
       ;; def=FStar.BigOps.fsti(191,37-191,48); use=FStar.BigOps.fst(81,4-86,31)
       (Valid
        ;; def=FStar.BigOps.fsti(191,37-191,48); use=FStar.BigOps.fst(81,4-86,31)
        (FStar.BigOps.reflexive
         uu___523
         x_1df73c8043d65092ff6c7956162b704a_1
         x_17d911a16004bef8105d8ed03513982d_2))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(81,4-86,31)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.BigOps.fsti(192,15-192,88); use=FStar.BigOps.fst(81,4-86,31)
           (or
            label_2
            ;; def=FStar.BigOps.fsti(192,15-192,88); use=FStar.BigOps.fst(81,4-86,31)
            (iff
             ;; def=FStar.BigOps.fsti(192,16-192,33); use=FStar.BigOps.fst(81,4-86,31)
             (Valid
              ;; def=FStar.BigOps.fsti(192,16-192,33); use=FStar.BigOps.fst(81,4-86,31)
              (FStar.BigOps.pairwise_and_
               uu___523
               x_1df73c8043d65092ff6c7956162b704a_1
               x_17d911a16004bef8105d8ed03513982d_2
               x_58fd26403d5f1d8aa429226dab62bc6a_3))
             ;; def=FStar.BigOps.fsti(192,39-192,87); use=FStar.BigOps.fst(81,4-86,31)
             (forall ((@x2 Term) (@x3 Term))
              (! (implies
                (and
                 (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1)
                 (HasType @x3 x_1df73c8043d65092ff6c7956162b704a_1)
                 ;; def=FStar.BigOps.fsti(192,52-192,62); use=FStar.BigOps.fst(81,4-86,31)
                 (Valid
                  ;; def=FStar.BigOps.fsti(192,52-192,62); use=FStar.BigOps.fst(81,4-86,31)
                  (FStar.List.Tot.Base.memP
                   uu___523
                   x_1df73c8043d65092ff6c7956162b704a_1
                   @x2
                   x_58fd26403d5f1d8aa429226dab62bc6a_3))
                 ;; def=FStar.BigOps.fsti(192,66-192,76); use=FStar.BigOps.fst(81,4-86,31)
                 (Valid
                  ;; def=FStar.BigOps.fsti(192,66-192,76); use=FStar.BigOps.fst(81,4-86,31)
                  (FStar.List.Tot.Base.memP
                   uu___523
                   x_1df73c8043d65092ff6c7956162b704a_1
                   @x3
                   x_58fd26403d5f1d8aa429226dab62bc6a_3)))
                ;; def=FStar.BigOps.fsti(192,81-192,86); use=FStar.BigOps.fst(81,4-86,31)
                (Valid
                 ;; def=FStar.BigOps.fsti(192,81-192,86); use=FStar.BigOps.fst(81,4-86,31)
                 (ApplyTT (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2) @x3)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(81,4-86,31)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(81,4-86,31)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(81,4-86,31)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(81,4-86,31)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(81,4-86,31)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(81,4-86,31)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(81,4-86,31)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(81,4-86,31)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(81,4-86,31)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(81,4-86,31)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(81,4-86,31)
         (and
          (implies
           ;; def=FStar.BigOps.fst(80,60-80,61); use=FStar.BigOps.fst(81,10-81,11)
           (and
            ;; def=FStar.BigOps.fst(80,60-80,61); use=FStar.BigOps.fst(81,10-81,11)
            (not
             ;; def=FStar.BigOps.fst(80,60-80,61); use=FStar.BigOps.fst(81,10-81,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___523
               x_1df73c8043d65092ff6c7956162b704a_1
               x_58fd26403d5f1d8aa429226dab62bc6a_3)))
            ;; def=FStar.BigOps.fst(80,60-80,61); use=FStar.BigOps.fst(81,10-81,11)
            (not
             ;; def=FStar.BigOps.fst(80,60-80,61); use=FStar.BigOps.fst(81,10-81,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___523
               x_1df73c8043d65092ff6c7956162b704a_1
               x_58fd26403d5f1d8aa429226dab62bc6a_3))))
           label_3)
          (implies
           ;; def=FStar.BigOps.fst(80,60-82,8); use=FStar.BigOps.fst(81,10-82,8)
           (=
            x_58fd26403d5f1d8aa429226dab62bc6a_3
            (Prims.Nil uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(82,12-82,29)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.BigOps.fsti(182,63-182,91); use=FStar.BigOps.fst(82,12-82,29)
               (=
                (FStar.BigOps.pairwise_and_
                 uu___523
                 x_1df73c8043d65092ff6c7956162b704a_1
                 x_17d911a16004bef8105d8ed03513982d_2
                 (Prims.Nil uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
                Prims.l_True))
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(82,12-82,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(82,12-82,29)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.BigOps.fst(81,4-86,31)
           (not
            ;; def=FStar.BigOps.fst(80,60-80,61); use=FStar.BigOps.fst(81,10-81,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___523
              x_1df73c8043d65092ff6c7956162b704a_1
              x_58fd26403d5f1d8aa429226dab62bc6a_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(81,4-86,31)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(81,4-86,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
                  ;; def=FStar.BigOps.fst(80,60-83,12); use=FStar.BigOps.fst(81,10-83,12)
                  (=
                   x_58fd26403d5f1d8aa429226dab62bc6a_3
                   (Prims.Cons uu___523 x_1df73c8043d65092ff6c7956162b704a_1 @x2 @x3)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(84,6-84,24)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.BigOps.fsti(186,12-186,86); use=FStar.BigOps.fst(84,6-84,24)
                     (=
                      (FStar.BigOps.pairwise_and_
                       uu___523
                       x_1df73c8043d65092ff6c7956162b704a_1
                       x_17d911a16004bef8105d8ed03513982d_2
                       (Prims.Cons uu___523 x_1df73c8043d65092ff6c7956162b704a_1 @x2 @x3))
                      (Prims.l_and
                       (FStar.BigOps.big_and_
                        uu___523
                        x_1df73c8043d65092ff6c7956162b704a_1
                        (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2)
                        @x3)
                       (FStar.BigOps.pairwise_and_
                        uu___523
                        x_1df73c8043d65092ff6c7956162b704a_1
                        x_17d911a16004bef8105d8ed03513982d_2
                        @x3))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(81,4-86,31)
                    (and
                     ;; def=FStar.BigOps.fst(81,4-86,31); use=FStar.BigOps.fst(85,29-85,31)
                     (or
                      label_4
                      ;; def=FStar.BigOps.fst(81,4-86,31); use=FStar.BigOps.fst(85,29-85,31)
                      (Valid
                       ;; def=FStar.BigOps.fst(81,4-86,31); use=FStar.BigOps.fst(85,29-85,31)
                       (Prims.precedes
                        uu___523
                        uu___523
                        (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1)
                        (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1)
                        @x3
                        x_58fd26403d5f1d8aa429226dab62bc6a_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(81,4-86,31)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
                         ;; def=FStar.BigOps.fsti(190,59-190,60); use=FStar.BigOps.fst(81,4-86,31)
                         (= @x3 @x5))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(85,6-85,26)
                        (and
                         ;; def=FStar.BigOps.fsti(191,22-191,33); use=FStar.BigOps.fst(85,6-85,26)
                         (or
                          label_5
                          ;; def=FStar.BigOps.fsti(191,22-191,33); use=FStar.BigOps.fst(85,6-85,26)
                          (Valid
                           ;; def=FStar.BigOps.fsti(191,22-191,33); use=FStar.BigOps.fst(85,6-85,26)
                           (FStar.BigOps.symmetric
                            uu___523
                            x_1df73c8043d65092ff6c7956162b704a_1
                            x_17d911a16004bef8105d8ed03513982d_2)))
                         ;; def=FStar.BigOps.fsti(191,37-191,48); use=FStar.BigOps.fst(85,6-85,26)
                         (or
                          label_6
                          ;; def=FStar.BigOps.fsti(191,37-191,48); use=FStar.BigOps.fst(85,6-85,26)
                          (Valid
                           ;; def=FStar.BigOps.fsti(191,37-191,48); use=FStar.BigOps.fst(85,6-85,26)
                           (FStar.BigOps.reflexive
                            uu___523
                            x_1df73c8043d65092ff6c7956162b704a_1
                            x_17d911a16004bef8105d8ed03513982d_2)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(85,6-85,26)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.BigOps.fsti(192,15-192,88); use=FStar.BigOps.fst(85,6-85,26)
                             (iff
                              ;; def=FStar.BigOps.fsti(192,16-192,33); use=FStar.BigOps.fst(85,6-85,26)
                              (Valid
                               ;; def=FStar.BigOps.fsti(192,16-192,33); use=FStar.BigOps.fst(85,6-85,26)
                               (FStar.BigOps.pairwise_and_
                                uu___523
                                x_1df73c8043d65092ff6c7956162b704a_1
                                x_17d911a16004bef8105d8ed03513982d_2
                                @x3))
                              ;; def=FStar.BigOps.fsti(192,39-192,87); use=FStar.BigOps.fst(85,6-85,26)
                              (forall ((@x7 Term) (@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 x_1df73c8043d65092ff6c7956162b704a_1)
                                  (HasType @x8 x_1df73c8043d65092ff6c7956162b704a_1)
                                  ;; def=FStar.BigOps.fsti(192,52-192,62); use=FStar.BigOps.fst(85,6-85,26)
                                  (Valid
                                   ;; def=FStar.BigOps.fsti(192,52-192,62); use=FStar.BigOps.fst(85,6-85,26)
                                   (FStar.List.Tot.Base.memP
                                    uu___523
                                    x_1df73c8043d65092ff6c7956162b704a_1
                                    @x7
                                    @x3))
                                  ;; def=FStar.BigOps.fsti(192,66-192,76); use=FStar.BigOps.fst(85,6-85,26)
                                  (Valid
                                   ;; def=FStar.BigOps.fsti(192,66-192,76); use=FStar.BigOps.fst(85,6-85,26)
                                   (FStar.List.Tot.Base.memP
                                    uu___523
                                    x_1df73c8043d65092ff6c7956162b704a_1
                                    @x8
                                    @x3)))
                                 ;; def=FStar.BigOps.fsti(192,81-192,86); use=FStar.BigOps.fst(85,6-85,26)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(192,81-192,86); use=FStar.BigOps.fst(85,6-85,26)
                                  (ApplyTT (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x7) @x8)))
                                :qid @query.11))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(86,6-86,21)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.BigOps.fsti(100,12-100,62); use=FStar.BigOps.fst(86,6-86,21)
                                (iff
                                 ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(86,6-86,21)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(86,6-86,21)
                                  (FStar.BigOps.big_and_
                                   uu___523
                                   x_1df73c8043d65092ff6c7956162b704a_1
                                   (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2)
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(100,31-100,61); use=FStar.BigOps.fst(86,6-86,21)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 x_1df73c8043d65092ff6c7956162b704a_1)
                                     ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(86,6-86,21)
                                     (Valid
                                      ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(86,6-86,21)
                                      (FStar.List.Tot.Base.memP
                                       uu___523
                                       x_1df73c8043d65092ff6c7956162b704a_1
                                       @x8
                                       @x3)))
                                    ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(86,6-86,21)
                                    (Valid
                                     ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(86,6-86,21)
                                     (ApplyTT (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2) @x8)))
                                   :qid @query.13))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(86,6-86,21)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(86,6-86,21)
                                (ApplyTT @x1 @x7)))
                              :qid @query.12)))
                           :qid @query.10))))
                       :qid @query.9))))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BigOps.pairwise_and'_forall, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.no_repeats_p (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.no_repeats_p.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.no_repeats_p; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2)
     (FStar.List.Tot.Base.no_repeats_p.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.no_repeats_p; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.no_repeats_p.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.no_repeats_p.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.no_repeats_p.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.no_repeats_p
;;; Fact-ids: Name FStar.List.Tot.Base.no_repeats_p; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.no_repeats_p.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        Prims.l_True
        (ite
         (is-Prims.Cons @lb4)
         (Prims.l_and
          (Prims.l_not
           (FStar.List.Tot.Base.memP @u1 @x2 (Prims.Cons_@hd @lb4) (Prims.Cons_@tl @lb4)))
          (FStar.List.Tot.Base.no_repeats_p.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.no_repeats_p.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.no_repeats_p; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.no_repeats_p.fuel_instrumented @u0 @u1 @x2 @x3) Prims.prop))
    :pattern ((FStar.List.Tot.Base.no_repeats_p.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.no_repeats_p.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.no_repeats_p; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(418,8-418,20); use=FStar.List.Tot.Base.fst(418,8-418,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.List.Tot.Base.no_repeats_p @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.no_repeats_p))
  :named typing_FStar.List.Tot.Base.no_repeats_p))
; free var typing
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
(push) ;; push{1
; universe local constant
(declare-fun uu___549 () Universe)
; a : Type (Type)
(declare-fun x_3a24cb799e4d20754e4bafa236189d83_1 () Term)
; binder_x_3a24cb799e4d20754e4bafa236189d83_1
;;; Fact-ids: 
(assert
 (! (HasType x_3a24cb799e4d20754e4bafa236189d83_1 (Tm_type uu___549))
  :named binder_x_3a24cb799e4d20754e4bafa236189d83_1))
; f : _: a -> _: a -> Prims.prop (_: a -> _: a -> Prims.prop)
(declare-fun x_1d70c7c312ee834d4f062e98abd4492a_2 () Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 (Universe) Term)
; kinding_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(88,42-88,68); use=FStar.BigOps.fst(88,54-88,68)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
  :named kinding_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(88,42-88,68); use=FStar.BigOps.fst(88,54-88,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u2)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
  :named FStar.BigOps_pre_typing_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
; interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(88,42-88,68); use=FStar.BigOps.fst(88,54-88,68)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u1))
     (and
      ;; def=FStar.BigOps.fst(88,42-88,68); use=FStar.BigOps.fst(88,54-88,68)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1)
          (HasType @x3 x_3a24cb799e4d20754e4bafa236189d83_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fst(88,42-88,68); use=FStar.BigOps.fst(88,54-88,68)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u1)))
    :qid FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
  :named FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
; binder_x_1d70c7c312ee834d4f062e98abd4492a_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_1d70c7c312ee834d4f062e98abd4492a_2
   (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 uu___549))
  :named binder_x_1d70c7c312ee834d4f062e98abd4492a_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_e9f7e982b2b68634d674ee1d0c7e80e1_3 () Term)
; binder_x_e9f7e982b2b68634d674ee1d0c7e80e1_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_e9f7e982b2b68634d674ee1d0c7e80e1_3
   (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
  :named binder_x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.BigOps.pairwise_and__forall_no_repeats (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.BigOps.pairwise_and__forall_no_repeats@tok (Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.BigOps.symmetric f /\ FStar.List.Tot.Base.no_repeats_p l /\
;   (forall (pure_result: Prims.unit).
;       (FStar.BigOps.pairwise_and' f l <==>
;         (forall (x: a) (y: a).
;             FStar.List.Tot.Base.memP x l /\ FStar.List.Tot.Base.memP y l /\ ~(x == y) ==> f x y)) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==>
;         (forall (pure_result: Prims.unit).
;             FStar.BigOps.pairwise_and' f [] == Prims.l_True ==> k pure_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.BigOps.pairwise_and' f (b :: b) ==
;                 FStar.BigOps.big_and' (f b) b /\ FStar.BigOps.pairwise_and' f b ==>
;                 b << l /\
;                 (forall (any_result: Prims.list a).
;                     b == any_result ==>
;                     FStar.BigOps.symmetric f /\ FStar.List.Tot.Base.no_repeats_p b /\
;                     (forall (pure_result: Prims.unit).
;                         (FStar.BigOps.pairwise_and' f b <==>
;                           (forall (x: a) (y: a).
;                               FStar.List.Tot.Base.memP x b /\ FStar.List.Tot.Base.memP y b /\
;                               ~(x == y) ==>
;                               f x y)) ==>
;                         (forall (pure_result: Prims.unit).
;                             (FStar.BigOps.big_and' (f b) b <==>
;                               (forall (x: a). FStar.List.Tot.Base.memP x b ==> f b x)) ==>
;                             k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pairwise_and'_forall_no_repeats’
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
   ;; def=FStar.BigOps.fst(89,4-94,31); use=FStar.BigOps.fst(89,4-94,31)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.BigOps.fsti(197,22-197,33); use=FStar.BigOps.fst(89,4-94,31)
       (Valid
        ;; def=FStar.BigOps.fsti(197,22-197,33); use=FStar.BigOps.fst(89,4-94,31)
        (FStar.BigOps.symmetric
         uu___549
         x_3a24cb799e4d20754e4bafa236189d83_1
         x_1d70c7c312ee834d4f062e98abd4492a_2))
       ;; def=FStar.BigOps.fsti(197,37-197,53); use=FStar.BigOps.fst(89,4-94,31)
       (Valid
        ;; def=FStar.BigOps.fsti(197,37-197,53); use=FStar.BigOps.fst(89,4-94,31)
        (FStar.List.Tot.Base.no_repeats_p
         uu___549
         x_3a24cb799e4d20754e4bafa236189d83_1
         x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(89,4-94,31)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.BigOps.fsti(198,15-198,99); use=FStar.BigOps.fst(89,4-94,31)
           (or
            label_2
            ;; def=FStar.BigOps.fsti(198,15-198,99); use=FStar.BigOps.fst(89,4-94,31)
            (iff
             ;; def=FStar.BigOps.fsti(198,16-198,33); use=FStar.BigOps.fst(89,4-94,31)
             (Valid
              ;; def=FStar.BigOps.fsti(198,16-198,33); use=FStar.BigOps.fst(89,4-94,31)
              (FStar.BigOps.pairwise_and_
               uu___549
               x_3a24cb799e4d20754e4bafa236189d83_1
               x_1d70c7c312ee834d4f062e98abd4492a_2
               x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
             ;; def=FStar.BigOps.fsti(198,39-198,98); use=FStar.BigOps.fst(89,4-94,31)
             (forall ((@x2 Term) (@x3 Term))
              (! (implies
                (and
                 (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1)
                 (HasType @x3 x_3a24cb799e4d20754e4bafa236189d83_1)
                 ;; def=FStar.BigOps.fsti(198,52-198,62); use=FStar.BigOps.fst(89,4-94,31)
                 (Valid
                  ;; def=FStar.BigOps.fsti(198,52-198,62); use=FStar.BigOps.fst(89,4-94,31)
                  (FStar.List.Tot.Base.memP
                   uu___549
                   x_3a24cb799e4d20754e4bafa236189d83_1
                   @x2
                   x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
                 ;; def=FStar.BigOps.fsti(198,66-198,76); use=FStar.BigOps.fst(89,4-94,31)
                 (Valid
                  ;; def=FStar.BigOps.fsti(198,66-198,76); use=FStar.BigOps.fst(89,4-94,31)
                  (FStar.List.Tot.Base.memP
                   uu___549
                   x_3a24cb799e4d20754e4bafa236189d83_1
                   @x3
                   x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
                 ;; def=FStar.BigOps.fsti(198,80-198,87); use=FStar.BigOps.fst(89,4-94,31)
                 (not
                  ;; def=FStar.BigOps.fsti(198,80-198,87); use=FStar.BigOps.fst(89,4-94,31)
                  (= @x2 @x3)))
                ;; def=FStar.BigOps.fsti(198,92-198,97); use=FStar.BigOps.fst(89,4-94,31)
                (Valid
                 ;; def=FStar.BigOps.fsti(198,92-198,97); use=FStar.BigOps.fst(89,4-94,31)
                 (ApplyTT (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2) @x3)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(89,4-94,31)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(89,4-94,31)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(89,4-94,31)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(89,4-94,31)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(89,4-94,31)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(89,4-94,31)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(89,4-94,31)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(89,4-94,31)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(89,4-94,31)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(89,4-94,31)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(89,4-94,31)
         (and
          (implies
           ;; def=FStar.BigOps.fst(88,71-88,72); use=FStar.BigOps.fst(89,10-89,11)
           (and
            ;; def=FStar.BigOps.fst(88,71-88,72); use=FStar.BigOps.fst(89,10-89,11)
            (not
             ;; def=FStar.BigOps.fst(88,71-88,72); use=FStar.BigOps.fst(89,10-89,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___549
               x_3a24cb799e4d20754e4bafa236189d83_1
               x_e9f7e982b2b68634d674ee1d0c7e80e1_3)))
            ;; def=FStar.BigOps.fst(88,71-88,72); use=FStar.BigOps.fst(89,10-89,11)
            (not
             ;; def=FStar.BigOps.fst(88,71-88,72); use=FStar.BigOps.fst(89,10-89,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___549
               x_3a24cb799e4d20754e4bafa236189d83_1
               x_e9f7e982b2b68634d674ee1d0c7e80e1_3))))
           label_3)
          (implies
           ;; def=FStar.BigOps.fst(88,71-90,8); use=FStar.BigOps.fst(89,10-90,8)
           (=
            x_e9f7e982b2b68634d674ee1d0c7e80e1_3
            (Prims.Nil uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(90,12-90,29)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.BigOps.fsti(182,63-182,91); use=FStar.BigOps.fst(90,12-90,29)
               (=
                (FStar.BigOps.pairwise_and_
                 uu___549
                 x_3a24cb799e4d20754e4bafa236189d83_1
                 x_1d70c7c312ee834d4f062e98abd4492a_2
                 (Prims.Nil uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
                Prims.l_True))
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(90,12-90,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(90,12-90,29)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.BigOps.fst(89,4-94,31)
           (not
            ;; def=FStar.BigOps.fst(88,71-88,72); use=FStar.BigOps.fst(89,10-89,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___549
              x_3a24cb799e4d20754e4bafa236189d83_1
              x_e9f7e982b2b68634d674ee1d0c7e80e1_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(89,4-94,31)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(89,4-94,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
                  ;; def=FStar.BigOps.fst(88,71-91,12); use=FStar.BigOps.fst(89,10-91,12)
                  (=
                   x_e9f7e982b2b68634d674ee1d0c7e80e1_3
                   (Prims.Cons uu___549 x_3a24cb799e4d20754e4bafa236189d83_1 @x2 @x3)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(92,6-92,24)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.BigOps.fsti(186,12-186,86); use=FStar.BigOps.fst(92,6-92,24)
                     (=
                      (FStar.BigOps.pairwise_and_
                       uu___549
                       x_3a24cb799e4d20754e4bafa236189d83_1
                       x_1d70c7c312ee834d4f062e98abd4492a_2
                       (Prims.Cons uu___549 x_3a24cb799e4d20754e4bafa236189d83_1 @x2 @x3))
                      (Prims.l_and
                       (FStar.BigOps.big_and_
                        uu___549
                        x_3a24cb799e4d20754e4bafa236189d83_1
                        (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2)
                        @x3)
                       (FStar.BigOps.pairwise_and_
                        uu___549
                        x_3a24cb799e4d20754e4bafa236189d83_1
                        x_1d70c7c312ee834d4f062e98abd4492a_2
                        @x3))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(89,4-94,31)
                    (and
                     ;; def=FStar.BigOps.fst(89,4-94,31); use=FStar.BigOps.fst(93,40-93,42)
                     (or
                      label_4
                      ;; def=FStar.BigOps.fst(89,4-94,31); use=FStar.BigOps.fst(93,40-93,42)
                      (Valid
                       ;; def=FStar.BigOps.fst(89,4-94,31); use=FStar.BigOps.fst(93,40-93,42)
                       (Prims.precedes
                        uu___549
                        uu___549
                        (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1)
                        (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1)
                        @x3
                        x_e9f7e982b2b68634d674ee1d0c7e80e1_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(89,4-94,31)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
                         ;; def=FStar.BigOps.fsti(196,70-196,71); use=FStar.BigOps.fst(89,4-94,31)
                         (= @x3 @x5))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(93,6-93,37)
                        (and
                         ;; def=FStar.BigOps.fsti(197,22-197,33); use=FStar.BigOps.fst(93,6-93,37)
                         (or
                          label_5
                          ;; def=FStar.BigOps.fsti(197,22-197,33); use=FStar.BigOps.fst(93,6-93,37)
                          (Valid
                           ;; def=FStar.BigOps.fsti(197,22-197,33); use=FStar.BigOps.fst(93,6-93,37)
                           (FStar.BigOps.symmetric
                            uu___549
                            x_3a24cb799e4d20754e4bafa236189d83_1
                            x_1d70c7c312ee834d4f062e98abd4492a_2)))
                         ;; def=FStar.BigOps.fsti(197,37-197,53); use=FStar.BigOps.fst(93,6-93,37)
                         (or
                          label_6
                          ;; def=FStar.BigOps.fsti(197,37-197,53); use=FStar.BigOps.fst(93,6-93,37)
                          (Valid
                           ;; def=FStar.BigOps.fsti(197,37-197,53); use=FStar.BigOps.fst(93,6-93,37)
                           (FStar.List.Tot.Base.no_repeats_p
                            uu___549
                            x_3a24cb799e4d20754e4bafa236189d83_1
                            @x3)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(93,6-93,37)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.BigOps.fsti(198,15-198,99); use=FStar.BigOps.fst(93,6-93,37)
                             (iff
                              ;; def=FStar.BigOps.fsti(198,16-198,33); use=FStar.BigOps.fst(93,6-93,37)
                              (Valid
                               ;; def=FStar.BigOps.fsti(198,16-198,33); use=FStar.BigOps.fst(93,6-93,37)
                               (FStar.BigOps.pairwise_and_
                                uu___549
                                x_3a24cb799e4d20754e4bafa236189d83_1
                                x_1d70c7c312ee834d4f062e98abd4492a_2
                                @x3))
                              ;; def=FStar.BigOps.fsti(198,39-198,98); use=FStar.BigOps.fst(93,6-93,37)
                              (forall ((@x7 Term) (@x8 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 x_3a24cb799e4d20754e4bafa236189d83_1)
                                  (HasType @x8 x_3a24cb799e4d20754e4bafa236189d83_1)
                                  ;; def=FStar.BigOps.fsti(198,52-198,62); use=FStar.BigOps.fst(93,6-93,37)
                                  (Valid
                                   ;; def=FStar.BigOps.fsti(198,52-198,62); use=FStar.BigOps.fst(93,6-93,37)
                                   (FStar.List.Tot.Base.memP
                                    uu___549
                                    x_3a24cb799e4d20754e4bafa236189d83_1
                                    @x7
                                    @x3))
                                  ;; def=FStar.BigOps.fsti(198,66-198,76); use=FStar.BigOps.fst(93,6-93,37)
                                  (Valid
                                   ;; def=FStar.BigOps.fsti(198,66-198,76); use=FStar.BigOps.fst(93,6-93,37)
                                   (FStar.List.Tot.Base.memP
                                    uu___549
                                    x_3a24cb799e4d20754e4bafa236189d83_1
                                    @x8
                                    @x3))
                                  ;; def=FStar.BigOps.fsti(198,80-198,87); use=FStar.BigOps.fst(93,6-93,37)
                                  (not
                                   ;; def=FStar.BigOps.fsti(198,80-198,87); use=FStar.BigOps.fst(93,6-93,37)
                                   (= @x7 @x8)))
                                 ;; def=FStar.BigOps.fsti(198,92-198,97); use=FStar.BigOps.fst(93,6-93,37)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(198,92-198,97); use=FStar.BigOps.fst(93,6-93,37)
                                  (ApplyTT (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x7) @x8)))
                                :qid @query.11))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(94,6-94,21)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.BigOps.fsti(100,12-100,62); use=FStar.BigOps.fst(94,6-94,21)
                                (iff
                                 ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(94,6-94,21)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(100,13-100,25); use=FStar.BigOps.fst(94,6-94,21)
                                  (FStar.BigOps.big_and_
                                   uu___549
                                   x_3a24cb799e4d20754e4bafa236189d83_1
                                   (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2)
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(100,31-100,61); use=FStar.BigOps.fst(94,6-94,21)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 x_3a24cb799e4d20754e4bafa236189d83_1)
                                     ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(94,6-94,21)
                                     (Valid
                                      ;; def=FStar.BigOps.fsti(100,42-100,52); use=FStar.BigOps.fst(94,6-94,21)
                                      (FStar.List.Tot.Base.memP
                                       uu___549
                                       x_3a24cb799e4d20754e4bafa236189d83_1
                                       @x8
                                       @x3)))
                                    ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(94,6-94,21)
                                    (Valid
                                     ;; def=FStar.BigOps.fsti(100,57-100,60); use=FStar.BigOps.fst(94,6-94,21)
                                     (ApplyTT (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2) @x8)))
                                   :qid @query.13))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(94,6-94,21)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(94,6-94,21)
                                (ApplyTT @x1 @x7)))
                              :qid @query.12)))
                           :qid @query.10))))
                       :qid @query.9))))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BigOps.pairwise_and'_forall_no_repeats, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BigOps.pairwise_or_ (Universe Term Term Term) Term)
; Equation for FStar.BigOps.pairwise_or'
;;; Fact-ids: Name FStar.BigOps.pairwise_or'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(213,4-213,16); use=FStar.BigOps.fsti(213,4-213,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BigOps.pairwise_or_ @u0 @x1 @x2 @x3)
     (FStar.BigOps.pairwise_op_ @u0 U_zero @x1 Prims.prop Prims.l_or@tok @x2 @x3 Prims.l_False))
    :pattern ((FStar.BigOps.pairwise_or_ @u0 @x1 @x2 @x3))
    :qid equation_FStar.BigOps.pairwise_or_))
  :named equation_FStar.BigOps.pairwise_or_))
; free var typing
;;; Fact-ids: Name FStar.BigOps.pairwise_or'; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(213,4-213,16); use=FStar.BigOps.fsti(213,4-213,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.BigOps.pairwise_or_ @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.BigOps.pairwise_or_ @u0 @x1 @x2 @x3))
    :qid typing_FStar.BigOps.pairwise_or_))
  :named typing_FStar.BigOps.pairwise_or_))
(push) ;; push{1
; universe local constant
(declare-fun uu___80 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> _: a -> Prims.prop)).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.pairwise_or' f [] == Prims.l_False ==> p pure_result) ==>
;     FStar.BigOps.pairwise_or' f [] == Prims.l_False /\
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.pairwise_or' f [] == Prims.l_False ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pairwise_or'_nil’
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
       (HasType @x0 (Tm_type uu___80))
       (HasType @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 uu___80)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(98,4-98,39)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.BigOps.fsti(216,62-216,90); use=FStar.BigOps.fst(98,4-98,39)
              (or
               label_2
               ;; def=FStar.BigOps.fsti(216,62-216,90); use=FStar.BigOps.fst(98,4-98,39)
               (= (FStar.BigOps.pairwise_or_ uu___80 @x0 @x1 (Prims.Nil uu___80 @x0)) Prims.l_False)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(98,4-98,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(98,4-98,39)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(98,4-98,39)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(98,4-98,39)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(98,4-98,39)
         (and
          ;; def=FStar.BigOps.fst(98,11-98,39); use=FStar.BigOps.fst(98,11-98,39)
          (or
           label_3
           ;; def=FStar.BigOps.fst(98,11-98,39); use=FStar.BigOps.fst(98,11-98,39)
           (= (FStar.BigOps.pairwise_or_ uu___80 @x0 @x1 (Prims.Nil uu___80 @x0)) Prims.l_False))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(98,4-98,39)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.BigOps.fst(98,11-98,39); use=FStar.BigOps.fst(98,4-98,10)
              (= (FStar.BigOps.pairwise_or_ uu___80 @x0 @x1 (Prims.Nil uu___80 @x0)) Prims.l_False))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(98,4-98,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(98,4-98,39)
              (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.BigOps.pairwise_or'_nil, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___160 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (f: (_: a -> _: a -> Prims.prop)) (hd: a) (tl: Prims.list a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.pairwise_or' f (hd :: tl) ==
;         (FStar.BigOps.big_or' (f hd) tl \/ FStar.BigOps.pairwise_or' f tl) ==>
;         p pure_result) ==>
;     FStar.BigOps.pairwise_or' f (hd :: tl) ==
;     (FStar.BigOps.big_or' (f hd) tl \/ FStar.BigOps.pairwise_or' f tl) /\
;     (forall (pure_result: Prims.unit).
;         FStar.BigOps.pairwise_or' f (hd :: tl) ==
;         (FStar.BigOps.big_or' (f hd) tl \/ FStar.BigOps.pairwise_or' f tl) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pairwise_or'_cons’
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
       (HasType @x0 (Tm_type uu___160))
       (HasType @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 uu___160))
       (HasType @x2 @x0)
       (HasType @x3 (Prims.list uu___160 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(101,4-101,80)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.BigOps.fsti(220,12-220,83); use=FStar.BigOps.fst(101,4-101,80)
              (or
               label_2
               ;; def=FStar.BigOps.fsti(220,12-220,83); use=FStar.BigOps.fst(101,4-101,80)
               (=
                (FStar.BigOps.pairwise_or_ uu___160 @x0 @x1 (Prims.Cons uu___160 @x0 @x2 @x3))
                (Prims.l_or
                 (FStar.BigOps.big_or_ uu___160 @x0 (ApplyTT @x1 @x2) @x3)
                 (FStar.BigOps.pairwise_or_ uu___160 @x0 @x1 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(101,4-101,80)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(101,4-101,80)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(101,4-101,80)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(101,4-101,80)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(101,4-101,80)
         (and
          ;; def=FStar.BigOps.fst(101,11-101,80); use=FStar.BigOps.fst(101,11-101,80)
          (or
           label_3
           ;; def=FStar.BigOps.fst(101,11-101,80); use=FStar.BigOps.fst(101,11-101,80)
           (=
            (FStar.BigOps.pairwise_or_ uu___160 @x0 @x1 (Prims.Cons uu___160 @x0 @x2 @x3))
            (Prims.l_or
             (FStar.BigOps.big_or_ uu___160 @x0 (ApplyTT @x1 @x2) @x3)
             (FStar.BigOps.pairwise_or_ uu___160 @x0 @x1 @x3))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(101,4-101,80)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.BigOps.fst(101,11-101,80); use=FStar.BigOps.fst(101,4-101,10)
              (=
               (FStar.BigOps.pairwise_or_ uu___160 @x0 @x1 (Prims.Cons uu___160 @x0 @x2 @x3))
               (Prims.l_or
                (FStar.BigOps.big_or_ uu___160 @x0 (ApplyTT @x1 @x2) @x3)
                (FStar.BigOps.pairwise_or_ uu___160 @x0 @x1 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(101,4-101,80)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(101,4-101,80)
              (ApplyTT @x4 @x5)))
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

; QUERY ID: (FStar.BigOps.pairwise_or'_cons, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BigOps.anti_reflexive (Universe Term Term) Term)
(declare-fun Tm_abs_3e27678f69a60ae5c0d249eddf7be15e (Term Universe Term) Term)
; Equation for FStar.BigOps.anti_reflexive
;;; Fact-ids: Name FStar.BigOps.anti_reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(170,4-170,18); use=FStar.BigOps.fsti(170,4-170,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BigOps.anti_reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_3e27678f69a60ae5c0d249eddf7be15e @x1 @u0 @x2)))
    :pattern ((FStar.BigOps.anti_reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.BigOps.anti_reflexive))
  :named defn_equation_FStar.BigOps.anti_reflexive))
; Equation for FStar.BigOps.anti_reflexive
;;; Fact-ids: Name FStar.BigOps.anti_reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(170,4-170,18); use=FStar.BigOps.fsti(170,4-170,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.BigOps.anti_reflexive @u0 @x1 @x2))
     ;; def=FStar.BigOps.fsti(170,54-170,72); use=FStar.BigOps.fsti(170,54-170,72)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.BigOps.fsti(170,64-170,72); use=FStar.BigOps.fsti(170,64-170,72)
        (not
         ;; def=FStar.BigOps.fsti(170,65-170,72); use=FStar.BigOps.fsti(170,65-170,72)
         (Valid
          ;; def=FStar.BigOps.fsti(170,65-170,72); use=FStar.BigOps.fsti(170,65-170,72)
          (ApplyTT (ApplyTT @x2 @x3) @x3))))
       :qid equation_FStar.BigOps.anti_reflexive.1)))
    :pattern ((FStar.BigOps.anti_reflexive @u0 @x1 @x2))
    :qid equation_FStar.BigOps.anti_reflexive))
  :named equation_FStar.BigOps.anti_reflexive))
; interpretation_Tm_abs_3e27678f69a60ae5c0d249eddf7be15e
;;; Fact-ids: Name FStar.BigOps.anti_reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(170,54-170,72); use=FStar.BigOps.fsti(170,54-170,72)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3e27678f69a60ae5c0d249eddf7be15e @x1 @u2 @x3) @x0)
     (Prims.l_not (ApplyTT (ApplyTT @x3 @x0) @x0)))
    :pattern ((ApplyTT (Tm_abs_3e27678f69a60ae5c0d249eddf7be15e @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_3e27678f69a60ae5c0d249eddf7be15e))
  :named interpretation_Tm_abs_3e27678f69a60ae5c0d249eddf7be15e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.BigOps.anti_reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(170,54-170,72); use=FStar.BigOps.fsti(170,54-170,72)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_3e27678f69a60ae5c0d249eddf7be15e @x1 @u0 @x2)))
     ;; def=FStar.BigOps.fsti(170,54-170,72); use=FStar.BigOps.fsti(170,54-170,72)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.BigOps.fsti(170,64-170,72); use=FStar.BigOps.fsti(170,64-170,72)
        (not
         ;; def=FStar.BigOps.fsti(170,65-170,72); use=FStar.BigOps.fsti(170,65-170,72)
         (Valid
          ;; def=FStar.BigOps.fsti(170,65-170,72); use=FStar.BigOps.fsti(170,65-170,72)
          (ApplyTT (ApplyTT @x2 @x3) @x3))))
       :qid l_quant_interp_86be5f3fda3053a56695206f97b56f2f.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_3e27678f69a60ae5c0d249eddf7be15e @x1 @u0 @x2))))
    :qid l_quant_interp_86be5f3fda3053a56695206f97b56f2f))
  :named l_quant_interp_86be5f3fda3053a56695206f97b56f2f))
; free var typing
;;; Fact-ids: Name FStar.BigOps.anti_reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(170,4-170,18); use=FStar.BigOps.fsti(170,4-170,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
     (HasType (FStar.BigOps.anti_reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.BigOps.anti_reflexive @u0 @x1 @x2))
    :qid typing_FStar.BigOps.anti_reflexive))
  :named typing_FStar.BigOps.anti_reflexive))
; typing_Tm_abs_3e27678f69a60ae5c0d249eddf7be15e
;;; Fact-ids: Name FStar.BigOps.anti_reflexive; Namespace FStar.BigOps
(assert
 (! ;; def=FStar.BigOps.fsti(170,54-170,72); use=FStar.BigOps.fsti(170,54-170,72)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_3e27678f69a60ae5c0d249eddf7be15e @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_3e27678f69a60ae5c0d249eddf7be15e @x0 @u1 @x2))
    :qid typing_Tm_abs_3e27678f69a60ae5c0d249eddf7be15e))
  :named typing_Tm_abs_3e27678f69a60ae5c0d249eddf7be15e))
(push) ;; push{1
; universe local constant
(declare-fun uu___523 () Universe)
; a : Type (Type)
(declare-fun x_1df73c8043d65092ff6c7956162b704a_1 () Term)
; binder_x_1df73c8043d65092ff6c7956162b704a_1
;;; Fact-ids: 
(assert
 (! (HasType x_1df73c8043d65092ff6c7956162b704a_1 (Tm_type uu___523))
  :named binder_x_1df73c8043d65092ff6c7956162b704a_1))
; f : _: a -> _: a -> Prims.prop (_: a -> _: a -> Prims.prop)
(declare-fun x_17d911a16004bef8105d8ed03513982d_2 () Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 (Universe) Term)
; kinding_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(103,30-103,56); use=FStar.BigOps.fst(103,42-103,56)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
  :named kinding_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(103,30-103,56); use=FStar.BigOps.fst(103,42-103,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u2)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
  :named FStar.BigOps_pre_typing_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
; interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(103,30-103,56); use=FStar.BigOps.fst(103,42-103,56)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u1))
     (and
      ;; def=FStar.BigOps.fst(103,30-103,56); use=FStar.BigOps.fst(103,42-103,56)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1)
          (HasType @x3 x_1df73c8043d65092ff6c7956162b704a_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fst(103,30-103,56); use=FStar.BigOps.fst(103,42-103,56)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 @u1)))
    :qid FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
  :named FStar.BigOps_interpretation_Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467))
; binder_x_17d911a16004bef8105d8ed03513982d_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_17d911a16004bef8105d8ed03513982d_2
   (Tm_arrow_fe59ccc33ae118b85c1f24b0adec8467 uu___523))
  :named binder_x_17d911a16004bef8105d8ed03513982d_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_58fd26403d5f1d8aa429226dab62bc6a_3 () Term)
; binder_x_58fd26403d5f1d8aa429226dab62bc6a_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_58fd26403d5f1d8aa429226dab62bc6a_3
   (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
  :named binder_x_58fd26403d5f1d8aa429226dab62bc6a_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.BigOps.pairwise_or__exists (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.BigOps.pairwise_or__exists@tok (Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.BigOps.symmetric f /\ FStar.BigOps.anti_reflexive f /\
;   (forall (pure_result: Prims.unit).
;       (FStar.BigOps.pairwise_or' f l <==>
;         (exists (x: a) (y: a). FStar.List.Tot.Base.memP x l /\ FStar.List.Tot.Base.memP y l /\ f x y
;         )) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==>
;         (forall (pure_result: Prims.unit).
;             FStar.BigOps.pairwise_or' f [] == Prims.l_False ==> k pure_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.BigOps.pairwise_or' f (b :: b) ==
;                 (FStar.BigOps.big_or' (f b) b \/ FStar.BigOps.pairwise_or' f b) ==>
;                 b << l /\
;                 (forall (any_result: Prims.list a).
;                     b == any_result ==>
;                     FStar.BigOps.symmetric f /\ FStar.BigOps.anti_reflexive f /\
;                     (forall (pure_result: Prims.unit).
;                         (FStar.BigOps.pairwise_or' f b <==>
;                           (exists (x: a) (y: a).
;                               FStar.List.Tot.Base.memP x b /\ FStar.List.Tot.Base.memP y b /\ f x y)
;                         ) ==>
;                         (forall (pure_result: Prims.unit).
;                             (FStar.BigOps.big_or' (f b) b <==>
;                               (exists (x: a). FStar.List.Tot.Base.memP x b /\ f b x)) ==>
;                             k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pairwise_or'_exists’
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
   ;; def=FStar.BigOps.fst(104,4-109,30); use=FStar.BigOps.fst(104,4-109,30)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.BigOps.fsti(226,22-226,33); use=FStar.BigOps.fst(104,4-109,30)
       (Valid
        ;; def=FStar.BigOps.fsti(226,22-226,33); use=FStar.BigOps.fst(104,4-109,30)
        (FStar.BigOps.symmetric
         uu___523
         x_1df73c8043d65092ff6c7956162b704a_1
         x_17d911a16004bef8105d8ed03513982d_2))
       ;; def=FStar.BigOps.fsti(226,37-226,53); use=FStar.BigOps.fst(104,4-109,30)
       (Valid
        ;; def=FStar.BigOps.fsti(226,37-226,53); use=FStar.BigOps.fst(104,4-109,30)
        (FStar.BigOps.anti_reflexive
         uu___523
         x_1df73c8043d65092ff6c7956162b704a_1
         x_17d911a16004bef8105d8ed03513982d_2))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(104,4-109,30)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.BigOps.fsti(227,15-227,86); use=FStar.BigOps.fst(104,4-109,30)
           (or
            label_2
            ;; def=FStar.BigOps.fsti(227,15-227,86); use=FStar.BigOps.fst(104,4-109,30)
            (iff
             ;; def=FStar.BigOps.fsti(227,16-227,32); use=FStar.BigOps.fst(104,4-109,30)
             (Valid
              ;; def=FStar.BigOps.fsti(227,16-227,32); use=FStar.BigOps.fst(104,4-109,30)
              (FStar.BigOps.pairwise_or_
               uu___523
               x_1df73c8043d65092ff6c7956162b704a_1
               x_17d911a16004bef8105d8ed03513982d_2
               x_58fd26403d5f1d8aa429226dab62bc6a_3))
             ;; def=FStar.BigOps.fsti(227,38-227,85); use=FStar.BigOps.fst(104,4-109,30)
             (exists ((@x2 Term) (@x3 Term))
              (! (and
                (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1)
                (HasType @x3 x_1df73c8043d65092ff6c7956162b704a_1)
                ;; def=FStar.BigOps.fsti(227,51-227,61); use=FStar.BigOps.fst(104,4-109,30)
                (Valid
                 ;; def=FStar.BigOps.fsti(227,51-227,61); use=FStar.BigOps.fst(104,4-109,30)
                 (FStar.List.Tot.Base.memP
                  uu___523
                  x_1df73c8043d65092ff6c7956162b704a_1
                  @x2
                  x_58fd26403d5f1d8aa429226dab62bc6a_3))
                ;; def=FStar.BigOps.fsti(227,65-227,75); use=FStar.BigOps.fst(104,4-109,30)
                (Valid
                 ;; def=FStar.BigOps.fsti(227,65-227,75); use=FStar.BigOps.fst(104,4-109,30)
                 (FStar.List.Tot.Base.memP
                  uu___523
                  x_1df73c8043d65092ff6c7956162b704a_1
                  @x3
                  x_58fd26403d5f1d8aa429226dab62bc6a_3))
                ;; def=FStar.BigOps.fsti(227,79-227,84); use=FStar.BigOps.fst(104,4-109,30)
                (Valid
                 ;; def=FStar.BigOps.fsti(227,79-227,84); use=FStar.BigOps.fst(104,4-109,30)
                 (ApplyTT (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2) @x3)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(104,4-109,30)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(104,4-109,30)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(104,4-109,30)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(104,4-109,30)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(104,4-109,30)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(104,4-109,30)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(104,4-109,30)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(104,4-109,30)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(104,4-109,30)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(104,4-109,30)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(104,4-109,30)
         (and
          (implies
           ;; def=FStar.BigOps.fst(103,59-103,60); use=FStar.BigOps.fst(104,10-104,11)
           (and
            ;; def=FStar.BigOps.fst(103,59-103,60); use=FStar.BigOps.fst(104,10-104,11)
            (not
             ;; def=FStar.BigOps.fst(103,59-103,60); use=FStar.BigOps.fst(104,10-104,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___523
               x_1df73c8043d65092ff6c7956162b704a_1
               x_58fd26403d5f1d8aa429226dab62bc6a_3)))
            ;; def=FStar.BigOps.fst(103,59-103,60); use=FStar.BigOps.fst(104,10-104,11)
            (not
             ;; def=FStar.BigOps.fst(103,59-103,60); use=FStar.BigOps.fst(104,10-104,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___523
               x_1df73c8043d65092ff6c7956162b704a_1
               x_58fd26403d5f1d8aa429226dab62bc6a_3))))
           label_3)
          (implies
           ;; def=FStar.BigOps.fst(103,59-105,8); use=FStar.BigOps.fst(104,10-105,8)
           (=
            x_58fd26403d5f1d8aa429226dab62bc6a_3
            (Prims.Nil uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(105,12-105,28)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.BigOps.fsti(216,62-216,90); use=FStar.BigOps.fst(105,12-105,28)
               (=
                (FStar.BigOps.pairwise_or_
                 uu___523
                 x_1df73c8043d65092ff6c7956162b704a_1
                 x_17d911a16004bef8105d8ed03513982d_2
                 (Prims.Nil uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
                Prims.l_False))
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(105,12-105,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(105,12-105,28)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.BigOps.fst(104,4-109,30)
           (not
            ;; def=FStar.BigOps.fst(103,59-103,60); use=FStar.BigOps.fst(104,10-104,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___523
              x_1df73c8043d65092ff6c7956162b704a_1
              x_58fd26403d5f1d8aa429226dab62bc6a_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(104,4-109,30)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_1df73c8043d65092ff6c7956162b704a_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(104,4-109,30)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
                  ;; def=FStar.BigOps.fst(103,59-106,12); use=FStar.BigOps.fst(104,10-106,12)
                  (=
                   x_58fd26403d5f1d8aa429226dab62bc6a_3
                   (Prims.Cons uu___523 x_1df73c8043d65092ff6c7956162b704a_1 @x2 @x3)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(107,6-107,23)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.BigOps.fsti(220,12-220,83); use=FStar.BigOps.fst(107,6-107,23)
                     (=
                      (FStar.BigOps.pairwise_or_
                       uu___523
                       x_1df73c8043d65092ff6c7956162b704a_1
                       x_17d911a16004bef8105d8ed03513982d_2
                       (Prims.Cons uu___523 x_1df73c8043d65092ff6c7956162b704a_1 @x2 @x3))
                      (Prims.l_or
                       (FStar.BigOps.big_or_
                        uu___523
                        x_1df73c8043d65092ff6c7956162b704a_1
                        (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2)
                        @x3)
                       (FStar.BigOps.pairwise_or_
                        uu___523
                        x_1df73c8043d65092ff6c7956162b704a_1
                        x_17d911a16004bef8105d8ed03513982d_2
                        @x3))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(104,4-109,30)
                    (and
                     ;; def=FStar.BigOps.fst(104,4-109,30); use=FStar.BigOps.fst(108,28-108,30)
                     (or
                      label_4
                      ;; def=FStar.BigOps.fst(104,4-109,30); use=FStar.BigOps.fst(108,28-108,30)
                      (Valid
                       ;; def=FStar.BigOps.fst(104,4-109,30); use=FStar.BigOps.fst(108,28-108,30)
                       (Prims.precedes
                        uu___523
                        uu___523
                        (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1)
                        (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1)
                        @x3
                        x_58fd26403d5f1d8aa429226dab62bc6a_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(104,4-109,30)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___523 x_1df73c8043d65092ff6c7956162b704a_1))
                         ;; def=FStar.BigOps.fsti(225,58-225,59); use=FStar.BigOps.fst(104,4-109,30)
                         (= @x3 @x5))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(108,6-108,25)
                        (and
                         ;; def=FStar.BigOps.fsti(226,22-226,33); use=FStar.BigOps.fst(108,6-108,25)
                         (or
                          label_5
                          ;; def=FStar.BigOps.fsti(226,22-226,33); use=FStar.BigOps.fst(108,6-108,25)
                          (Valid
                           ;; def=FStar.BigOps.fsti(226,22-226,33); use=FStar.BigOps.fst(108,6-108,25)
                           (FStar.BigOps.symmetric
                            uu___523
                            x_1df73c8043d65092ff6c7956162b704a_1
                            x_17d911a16004bef8105d8ed03513982d_2)))
                         ;; def=FStar.BigOps.fsti(226,37-226,53); use=FStar.BigOps.fst(108,6-108,25)
                         (or
                          label_6
                          ;; def=FStar.BigOps.fsti(226,37-226,53); use=FStar.BigOps.fst(108,6-108,25)
                          (Valid
                           ;; def=FStar.BigOps.fsti(226,37-226,53); use=FStar.BigOps.fst(108,6-108,25)
                           (FStar.BigOps.anti_reflexive
                            uu___523
                            x_1df73c8043d65092ff6c7956162b704a_1
                            x_17d911a16004bef8105d8ed03513982d_2)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(108,6-108,25)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.BigOps.fsti(227,15-227,86); use=FStar.BigOps.fst(108,6-108,25)
                             (iff
                              ;; def=FStar.BigOps.fsti(227,16-227,32); use=FStar.BigOps.fst(108,6-108,25)
                              (Valid
                               ;; def=FStar.BigOps.fsti(227,16-227,32); use=FStar.BigOps.fst(108,6-108,25)
                               (FStar.BigOps.pairwise_or_
                                uu___523
                                x_1df73c8043d65092ff6c7956162b704a_1
                                x_17d911a16004bef8105d8ed03513982d_2
                                @x3))
                              ;; def=FStar.BigOps.fsti(227,38-227,85); use=FStar.BigOps.fst(108,6-108,25)
                              (exists ((@x7 Term) (@x8 Term))
                               (! (and
                                 (HasType @x7 x_1df73c8043d65092ff6c7956162b704a_1)
                                 (HasType @x8 x_1df73c8043d65092ff6c7956162b704a_1)
                                 ;; def=FStar.BigOps.fsti(227,51-227,61); use=FStar.BigOps.fst(108,6-108,25)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(227,51-227,61); use=FStar.BigOps.fst(108,6-108,25)
                                  (FStar.List.Tot.Base.memP
                                   uu___523
                                   x_1df73c8043d65092ff6c7956162b704a_1
                                   @x7
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(227,65-227,75); use=FStar.BigOps.fst(108,6-108,25)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(227,65-227,75); use=FStar.BigOps.fst(108,6-108,25)
                                  (FStar.List.Tot.Base.memP
                                   uu___523
                                   x_1df73c8043d65092ff6c7956162b704a_1
                                   @x8
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(227,79-227,84); use=FStar.BigOps.fst(108,6-108,25)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(227,79-227,84); use=FStar.BigOps.fst(108,6-108,25)
                                  (ApplyTT (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x7) @x8)))
                                :qid @query.11))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(109,6-109,20)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.BigOps.fsti(126,12-126,60); use=FStar.BigOps.fst(109,6-109,20)
                                (iff
                                 ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(109,6-109,20)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(109,6-109,20)
                                  (FStar.BigOps.big_or_
                                   uu___523
                                   x_1df73c8043d65092ff6c7956162b704a_1
                                   (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2)
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(126,30-126,59); use=FStar.BigOps.fst(109,6-109,20)
                                 (exists ((@x8 Term))
                                  (! (and
                                    (HasType @x8 x_1df73c8043d65092ff6c7956162b704a_1)
                                    ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(109,6-109,20)
                                    (Valid
                                     ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(109,6-109,20)
                                     (FStar.List.Tot.Base.memP
                                      uu___523
                                      x_1df73c8043d65092ff6c7956162b704a_1
                                      @x8
                                      @x3))
                                    ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(109,6-109,20)
                                    (Valid
                                     ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(109,6-109,20)
                                     (ApplyTT (ApplyTT x_17d911a16004bef8105d8ed03513982d_2 @x2) @x8)))
                                   :qid @query.13))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(109,6-109,20)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(109,6-109,20)
                                (ApplyTT @x1 @x7)))
                              :qid @query.12)))
                           :qid @query.10))))
                       :qid @query.9))))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BigOps.pairwise_or'_exists, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___549 () Universe)
; a : Type (Type)
(declare-fun x_3a24cb799e4d20754e4bafa236189d83_1 () Term)
; binder_x_3a24cb799e4d20754e4bafa236189d83_1
;;; Fact-ids: 
(assert
 (! (HasType x_3a24cb799e4d20754e4bafa236189d83_1 (Tm_type uu___549))
  :named binder_x_3a24cb799e4d20754e4bafa236189d83_1))
; f : _: a -> _: a -> Prims.prop (_: a -> _: a -> Prims.prop)
(declare-fun x_1d70c7c312ee834d4f062e98abd4492a_2 () Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 (Universe) Term)
; kinding_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(111,41-111,67); use=FStar.BigOps.fst(111,53-111,67)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
  :named kinding_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(111,41-111,67); use=FStar.BigOps.fst(111,53-111,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u2)))
    :qid FStar.BigOps_pre_typing_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
  :named FStar.BigOps_pre_typing_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
; interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41
;;; Fact-ids: 
(assert
 (! ;; def=FStar.BigOps.fst(111,41-111,67); use=FStar.BigOps.fst(111,53-111,67)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u1))
     (and
      ;; def=FStar.BigOps.fst(111,41-111,67); use=FStar.BigOps.fst(111,53-111,67)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1)
          (HasType @x3 x_3a24cb799e4d20754e4bafa236189d83_1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41.1))
      (IsTotFun @x0)
      ;; def=FStar.BigOps.fst(111,41-111,67); use=FStar.BigOps.fst(111,53-111,67)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 @u1)))
    :qid FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
  :named FStar.BigOps_interpretation_Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41))
; binder_x_1d70c7c312ee834d4f062e98abd4492a_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_1d70c7c312ee834d4f062e98abd4492a_2
   (Tm_arrow_3137c45a10665ba6ab90bd9dc80d0b41 uu___549))
  :named binder_x_1d70c7c312ee834d4f062e98abd4492a_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_e9f7e982b2b68634d674ee1d0c7e80e1_3 () Term)
; binder_x_e9f7e982b2b68634d674ee1d0c7e80e1_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_e9f7e982b2b68634d674ee1d0c7e80e1_3
   (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
  :named binder_x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.BigOps.pairwise_or__exists_no_repeats (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.BigOps.pairwise_or__exists_no_repeats@tok (Universe) Term)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.BigOps.symmetric f /\ FStar.List.Tot.Base.no_repeats_p l /\
;   (forall (pure_result: Prims.unit).
;       (FStar.BigOps.pairwise_or' f l <==>
;         (exists (x: a) (y: a).
;             FStar.List.Tot.Base.memP x l /\ FStar.List.Tot.Base.memP y l /\ ~(x == y) /\ f x y)) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;       (l == [] ==>
;         (forall (pure_result: Prims.unit).
;             FStar.BigOps.pairwise_or' f [] == Prims.l_False ==> k pure_result)) /\
;       (~(Nil? l) ==>
;         (forall (b: a) (b: Prims.list a).
;             l == b :: b ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.BigOps.pairwise_or' f (b :: b) ==
;                 (FStar.BigOps.big_or' (f b) b \/ FStar.BigOps.pairwise_or' f b) ==>
;                 b << l /\
;                 (forall (any_result: Prims.list a).
;                     b == any_result ==>
;                     FStar.BigOps.symmetric f /\ FStar.List.Tot.Base.no_repeats_p b /\
;                     (forall (pure_result: Prims.unit).
;                         (FStar.BigOps.pairwise_or' f b <==>
;                           (exists (x: a) (y: a).
;                               FStar.List.Tot.Base.memP x b /\ FStar.List.Tot.Base.memP y b /\
;                               ~(x == y) /\ f x y)) ==>
;                         (forall (pure_result: Prims.unit).
;                             (FStar.BigOps.big_or' (f b) b <==>
;                               (exists (x: a). FStar.List.Tot.Base.memP x b /\ f b x)) ==>
;                             k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pairwise_or'_exists_no_repeats’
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
   ;; def=FStar.BigOps.fst(112,4-117,30); use=FStar.BigOps.fst(112,4-117,30)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.BigOps.fsti(233,22-233,33); use=FStar.BigOps.fst(112,4-117,30)
       (Valid
        ;; def=FStar.BigOps.fsti(233,22-233,33); use=FStar.BigOps.fst(112,4-117,30)
        (FStar.BigOps.symmetric
         uu___549
         x_3a24cb799e4d20754e4bafa236189d83_1
         x_1d70c7c312ee834d4f062e98abd4492a_2))
       ;; def=FStar.BigOps.fsti(233,37-233,53); use=FStar.BigOps.fst(112,4-117,30)
       (Valid
        ;; def=FStar.BigOps.fsti(233,37-233,53); use=FStar.BigOps.fst(112,4-117,30)
        (FStar.List.Tot.Base.no_repeats_p
         uu___549
         x_3a24cb799e4d20754e4bafa236189d83_1
         x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
       ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(112,4-117,30)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.BigOps.fsti(234,15-234,97); use=FStar.BigOps.fst(112,4-117,30)
           (or
            label_2
            ;; def=FStar.BigOps.fsti(234,15-234,97); use=FStar.BigOps.fst(112,4-117,30)
            (iff
             ;; def=FStar.BigOps.fsti(234,16-234,32); use=FStar.BigOps.fst(112,4-117,30)
             (Valid
              ;; def=FStar.BigOps.fsti(234,16-234,32); use=FStar.BigOps.fst(112,4-117,30)
              (FStar.BigOps.pairwise_or_
               uu___549
               x_3a24cb799e4d20754e4bafa236189d83_1
               x_1d70c7c312ee834d4f062e98abd4492a_2
               x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
             ;; def=FStar.BigOps.fsti(234,38-234,96); use=FStar.BigOps.fst(112,4-117,30)
             (exists ((@x2 Term) (@x3 Term))
              (! (and
                (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1)
                (HasType @x3 x_3a24cb799e4d20754e4bafa236189d83_1)
                ;; def=FStar.BigOps.fsti(234,51-234,61); use=FStar.BigOps.fst(112,4-117,30)
                (Valid
                 ;; def=FStar.BigOps.fsti(234,51-234,61); use=FStar.BigOps.fst(112,4-117,30)
                 (FStar.List.Tot.Base.memP
                  uu___549
                  x_3a24cb799e4d20754e4bafa236189d83_1
                  @x2
                  x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
                ;; def=FStar.BigOps.fsti(234,65-234,75); use=FStar.BigOps.fst(112,4-117,30)
                (Valid
                 ;; def=FStar.BigOps.fsti(234,65-234,75); use=FStar.BigOps.fst(112,4-117,30)
                 (FStar.List.Tot.Base.memP
                  uu___549
                  x_3a24cb799e4d20754e4bafa236189d83_1
                  @x3
                  x_e9f7e982b2b68634d674ee1d0c7e80e1_3))
                ;; def=FStar.BigOps.fsti(234,79-234,86); use=FStar.BigOps.fst(112,4-117,30)
                (not
                 ;; def=FStar.BigOps.fsti(234,79-234,86); use=FStar.BigOps.fst(112,4-117,30)
                 (= @x2 @x3))
                ;; def=FStar.BigOps.fsti(234,90-234,95); use=FStar.BigOps.fst(112,4-117,30)
                (Valid
                 ;; def=FStar.BigOps.fsti(234,90-234,95); use=FStar.BigOps.fst(112,4-117,30)
                 (ApplyTT (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2) @x3)))
               :qid @query.2)))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(112,4-117,30)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(112,4-117,30)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(112,4-117,30)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(112,4-117,30)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(112,4-117,30)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.BigOps.fst(112,4-117,30)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(112,4-117,30)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.BigOps.fst(112,4-117,30)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(112,4-117,30)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.BigOps.fst(112,4-117,30)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(112,4-117,30)
         (and
          (implies
           ;; def=FStar.BigOps.fst(111,70-111,71); use=FStar.BigOps.fst(112,10-112,11)
           (and
            ;; def=FStar.BigOps.fst(111,70-111,71); use=FStar.BigOps.fst(112,10-112,11)
            (not
             ;; def=FStar.BigOps.fst(111,70-111,71); use=FStar.BigOps.fst(112,10-112,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___549
               x_3a24cb799e4d20754e4bafa236189d83_1
               x_e9f7e982b2b68634d674ee1d0c7e80e1_3)))
            ;; def=FStar.BigOps.fst(111,70-111,71); use=FStar.BigOps.fst(112,10-112,11)
            (not
             ;; def=FStar.BigOps.fst(111,70-111,71); use=FStar.BigOps.fst(112,10-112,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___549
               x_3a24cb799e4d20754e4bafa236189d83_1
               x_e9f7e982b2b68634d674ee1d0c7e80e1_3))))
           label_3)
          (implies
           ;; def=FStar.BigOps.fst(111,70-113,8); use=FStar.BigOps.fst(112,10-113,8)
           (=
            x_e9f7e982b2b68634d674ee1d0c7e80e1_3
            (Prims.Nil uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(113,12-113,28)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.unit)
               ;; def=FStar.BigOps.fsti(216,62-216,90); use=FStar.BigOps.fst(113,12-113,28)
               (=
                (FStar.BigOps.pairwise_or_
                 uu___549
                 x_3a24cb799e4d20754e4bafa236189d83_1
                 x_1d70c7c312ee834d4f062e98abd4492a_2
                 (Prims.Nil uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
                Prims.l_False))
              ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(113,12-113,28)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(113,12-113,28)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.BigOps.fst(112,4-117,30)
           (not
            ;; def=FStar.BigOps.fst(111,70-111,71); use=FStar.BigOps.fst(112,10-112,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___549
              x_3a24cb799e4d20754e4bafa236189d83_1
              x_e9f7e982b2b68634d674ee1d0c7e80e1_3)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(112,4-117,30)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_3a24cb799e4d20754e4bafa236189d83_1)
              ;; def=Prims.fst(381,28-381,49); use=FStar.BigOps.fst(112,4-117,30)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
                  ;; def=FStar.BigOps.fst(111,70-114,12); use=FStar.BigOps.fst(112,10-114,12)
                  (=
                   x_e9f7e982b2b68634d674ee1d0c7e80e1_3
                   (Prims.Cons uu___549 x_3a24cb799e4d20754e4bafa236189d83_1 @x2 @x3)))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(115,6-115,23)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.unit)
                     ;; def=FStar.BigOps.fsti(220,12-220,83); use=FStar.BigOps.fst(115,6-115,23)
                     (=
                      (FStar.BigOps.pairwise_or_
                       uu___549
                       x_3a24cb799e4d20754e4bafa236189d83_1
                       x_1d70c7c312ee834d4f062e98abd4492a_2
                       (Prims.Cons uu___549 x_3a24cb799e4d20754e4bafa236189d83_1 @x2 @x3))
                      (Prims.l_or
                       (FStar.BigOps.big_or_
                        uu___549
                        x_3a24cb799e4d20754e4bafa236189d83_1
                        (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2)
                        @x3)
                       (FStar.BigOps.pairwise_or_
                        uu___549
                        x_3a24cb799e4d20754e4bafa236189d83_1
                        x_1d70c7c312ee834d4f062e98abd4492a_2
                        @x3))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.BigOps.fst(112,4-117,30)
                    (and
                     ;; def=FStar.BigOps.fst(112,4-117,30); use=FStar.BigOps.fst(116,39-116,41)
                     (or
                      label_4
                      ;; def=FStar.BigOps.fst(112,4-117,30); use=FStar.BigOps.fst(116,39-116,41)
                      (Valid
                       ;; def=FStar.BigOps.fst(112,4-117,30); use=FStar.BigOps.fst(116,39-116,41)
                       (Prims.precedes
                        uu___549
                        uu___549
                        (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1)
                        (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1)
                        @x3
                        x_e9f7e982b2b68634d674ee1d0c7e80e1_3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.BigOps.fst(112,4-117,30)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Prims.list uu___549 x_3a24cb799e4d20754e4bafa236189d83_1))
                         ;; def=FStar.BigOps.fsti(232,69-232,70); use=FStar.BigOps.fst(112,4-117,30)
                         (= @x3 @x5))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.BigOps.fst(116,6-116,36)
                        (and
                         ;; def=FStar.BigOps.fsti(233,22-233,33); use=FStar.BigOps.fst(116,6-116,36)
                         (or
                          label_5
                          ;; def=FStar.BigOps.fsti(233,22-233,33); use=FStar.BigOps.fst(116,6-116,36)
                          (Valid
                           ;; def=FStar.BigOps.fsti(233,22-233,33); use=FStar.BigOps.fst(116,6-116,36)
                           (FStar.BigOps.symmetric
                            uu___549
                            x_3a24cb799e4d20754e4bafa236189d83_1
                            x_1d70c7c312ee834d4f062e98abd4492a_2)))
                         ;; def=FStar.BigOps.fsti(233,37-233,53); use=FStar.BigOps.fst(116,6-116,36)
                         (or
                          label_6
                          ;; def=FStar.BigOps.fsti(233,37-233,53); use=FStar.BigOps.fst(116,6-116,36)
                          (Valid
                           ;; def=FStar.BigOps.fsti(233,37-233,53); use=FStar.BigOps.fst(116,6-116,36)
                           (FStar.List.Tot.Base.no_repeats_p
                            uu___549
                            x_3a24cb799e4d20754e4bafa236189d83_1
                            @x3)))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(116,6-116,36)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.BigOps.fsti(234,15-234,97); use=FStar.BigOps.fst(116,6-116,36)
                             (iff
                              ;; def=FStar.BigOps.fsti(234,16-234,32); use=FStar.BigOps.fst(116,6-116,36)
                              (Valid
                               ;; def=FStar.BigOps.fsti(234,16-234,32); use=FStar.BigOps.fst(116,6-116,36)
                               (FStar.BigOps.pairwise_or_
                                uu___549
                                x_3a24cb799e4d20754e4bafa236189d83_1
                                x_1d70c7c312ee834d4f062e98abd4492a_2
                                @x3))
                              ;; def=FStar.BigOps.fsti(234,38-234,96); use=FStar.BigOps.fst(116,6-116,36)
                              (exists ((@x7 Term) (@x8 Term))
                               (! (and
                                 (HasType @x7 x_3a24cb799e4d20754e4bafa236189d83_1)
                                 (HasType @x8 x_3a24cb799e4d20754e4bafa236189d83_1)
                                 ;; def=FStar.BigOps.fsti(234,51-234,61); use=FStar.BigOps.fst(116,6-116,36)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(234,51-234,61); use=FStar.BigOps.fst(116,6-116,36)
                                  (FStar.List.Tot.Base.memP
                                   uu___549
                                   x_3a24cb799e4d20754e4bafa236189d83_1
                                   @x7
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(234,65-234,75); use=FStar.BigOps.fst(116,6-116,36)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(234,65-234,75); use=FStar.BigOps.fst(116,6-116,36)
                                  (FStar.List.Tot.Base.memP
                                   uu___549
                                   x_3a24cb799e4d20754e4bafa236189d83_1
                                   @x8
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(234,79-234,86); use=FStar.BigOps.fst(116,6-116,36)
                                 (not
                                  ;; def=FStar.BigOps.fsti(234,79-234,86); use=FStar.BigOps.fst(116,6-116,36)
                                  (= @x7 @x8))
                                 ;; def=FStar.BigOps.fsti(234,90-234,95); use=FStar.BigOps.fst(116,6-116,36)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(234,90-234,95); use=FStar.BigOps.fst(116,6-116,36)
                                  (ApplyTT (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x7) @x8)))
                                :qid @query.11))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.BigOps.fst(117,6-117,20)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.BigOps.fsti(126,12-126,60); use=FStar.BigOps.fst(117,6-117,20)
                                (iff
                                 ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(117,6-117,20)
                                 (Valid
                                  ;; def=FStar.BigOps.fsti(126,13-126,24); use=FStar.BigOps.fst(117,6-117,20)
                                  (FStar.BigOps.big_or_
                                   uu___549
                                   x_3a24cb799e4d20754e4bafa236189d83_1
                                   (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2)
                                   @x3))
                                 ;; def=FStar.BigOps.fsti(126,30-126,59); use=FStar.BigOps.fst(117,6-117,20)
                                 (exists ((@x8 Term))
                                  (! (and
                                    (HasType @x8 x_3a24cb799e4d20754e4bafa236189d83_1)
                                    ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(117,6-117,20)
                                    (Valid
                                     ;; def=FStar.BigOps.fsti(126,41-126,51); use=FStar.BigOps.fst(117,6-117,20)
                                     (FStar.List.Tot.Base.memP
                                      uu___549
                                      x_3a24cb799e4d20754e4bafa236189d83_1
                                      @x8
                                      @x3))
                                    ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(117,6-117,20)
                                    (Valid
                                     ;; def=FStar.BigOps.fsti(126,55-126,58); use=FStar.BigOps.fst(117,6-117,20)
                                     (ApplyTT (ApplyTT x_1d70c7c312ee834d4f062e98abd4492a_2 @x2) @x8)))
                                   :qid @query.13))))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(117,6-117,20)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.BigOps.fst(117,6-117,20)
                                (ApplyTT @x1 @x7)))
                              :qid @query.12)))
                           :qid @query.10))))
                       :qid @query.9))))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.BigOps.pairwise_or'_exists_no_repeats, 1)
; STATUS: unsat
