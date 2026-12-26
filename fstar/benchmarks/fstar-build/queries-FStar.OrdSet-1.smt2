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

(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.OrdSet.cmp (Term) Term)
(declare-fun FStar.OrdSet.ordset (Term Term) Term)
(declare-fun FStar.OrdSet.sorted (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.sorted.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.total_order (Term Term) Term)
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
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 (Term Term Term Term) Term)
(declare-fun Tm_abs_41df18bdc27f65559c03246730a77806 (Term Term Term) Term)
(declare-fun Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 (Term Term Term) Term)
(declare-fun Tm_abs_5095a085bf07aa102711fdc794a10d40 (Term Term) Term)
(declare-fun Tm_abs_86c2232049ba98db42e8f6d360efe23f (Term Term) Term)
(declare-fun Tm_abs_899358da1b845bf0f36f70489dce0c1b (Term Term Term) Term)
(declare-fun Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 (Term Term) Term)
; a2: a -> Prims.GTot prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> _: a -> bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_ab7002f28034b3367f374997a0b53d50 (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.OrdSet.sorted @x0 @x1 @x2)
     (FStar.OrdSet.sorted.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.OrdSet.sorted @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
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
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.OrdSet.sorted.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.OrdSet.sorted.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.sorted.fuel_instrumented))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,19); use=FStar.OrdSet.fsti(18,33-19,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.OrdSet.fsti(18,18-18,19); use=FStar.OrdSet.fsti(18,33-19,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.OrdSet_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1))
     (and
      ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named FStar.OrdSet_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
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
; Equation for FStar.OrdSet.total_order
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,5-18,16); use=FStar.OrdSet.fsti(18,5-18,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.OrdSet.total_order @x0 @x1)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_Forall U_zero @x0 (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1))
       (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)))
      (Prims.l_Forall U_zero @x0 (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1))))
    :pattern ((FStar.OrdSet.total_order @x0 @x1))
    :qid defn_equation_FStar.OrdSet.total_order))
  :named defn_equation_FStar.OrdSet.total_order))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Equation for FStar.OrdSet.cmp
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,5-23,8); use=FStar.OrdSet.fsti(23,5-23,8)
  (forall ((@x0 Term))
   (! (= (FStar.OrdSet.cmp @x0) (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0))
    :pattern ((FStar.OrdSet.cmp @x0))
    :qid equation_FStar.OrdSet.cmp))
  :named equation_FStar.OrdSet.cmp))
; Equation for FStar.OrdSet.ordset
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,5-19,11); use=FStar.OrdSet.fst(19,5-19,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.OrdSet.ordset @x0 @x1) (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1))
    :pattern ((FStar.OrdSet.ordset @x0 @x1))
    :qid equation_FStar.OrdSet.ordset))
  :named equation_FStar.OrdSet.ordset))
; Equation for FStar.OrdSet.total_order
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,5-18,16); use=FStar.OrdSet.fsti(18,5-18,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.OrdSet.total_order @x0 @x1))
     ;; def=FStar.OrdSet.fsti(19,3-21,38); use=FStar.OrdSet.fsti(19,3-21,38)
     (and
      ;; def=FStar.OrdSet.fsti(19,3-19,52); use=FStar.OrdSet.fsti(19,3-19,52)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 @x0)
          (HasType @x3 @x0)
          ;; def=FStar.OrdSet.fsti(19,19-19,26); use=FStar.OrdSet.fsti(19,19-19,26)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.OrdSet.fsti(19,30-19,37); use=FStar.OrdSet.fsti(19,30-19,37)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2)))
         ;; def=FStar.OrdSet.fsti(19,44-19,51); use=FStar.OrdSet.fsti(19,44-19,51)
         (= @x2 @x3))
        :qid equation_FStar.OrdSet.total_order.1))
      ;; def=FStar.OrdSet.fsti(20,4-20,53); use=FStar.OrdSet.fsti(20,4-20,53)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 @x0)
          (HasType @x3 @x0)
          (HasType @x4 @x0)
          ;; def=FStar.OrdSet.fsti(20,22-20,29); use=FStar.OrdSet.fsti(20,22-20,29)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.OrdSet.fsti(20,33-20,40); use=FStar.OrdSet.fsti(20,33-20,40)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x4)))
         ;; def=FStar.OrdSet.fsti(20,45-20,52); use=FStar.OrdSet.fsti(20,45-20,52)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x4)))
        :qid equation_FStar.OrdSet.total_order.2))
      ;; def=FStar.OrdSet.fsti(21,4-21,38); use=FStar.OrdSet.fsti(21,4-21,38)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x0) (HasType @x3 @x0))
         ;; def=FStar.OrdSet.fsti(21,19-21,37); use=FStar.OrdSet.fsti(21,19-21,37)
         (or
          ;; def=FStar.OrdSet.fsti(21,19-21,26); use=FStar.OrdSet.fsti(21,19-21,26)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.OrdSet.fsti(21,30-21,37); use=FStar.OrdSet.fsti(21,30-21,37)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2))))
        :qid equation_FStar.OrdSet.total_order.3))))
    :pattern ((FStar.OrdSet.total_order @x0 @x1))
    :qid equation_FStar.OrdSet.total_order))
  :named equation_FStar.OrdSet.total_order))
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
; Equation for fuel-instrumented recursive function: FStar.OrdSet.sorted
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (=
      (FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxBool true)
        (ite
         (and (is-Prims.Cons @lb4) (is-Prims.Nil (Prims.Cons_@tl @lb4)))
         (BoxBool true)
         (ite
          (and (is-Prims.Cons @lb4) (is-Prims.Cons (Prims.Cons_@tl @lb4)))
          (Prims.op_AmpAmp
           (Prims.op_AmpAmp
            (ApplyTT (ApplyTT @x2 (Prims.Cons_@hd @lb4)) (Prims.Cons_@hd (Prims.Cons_@tl @lb4)))
            (Prims.op_disEquality @x1 (Prims.Cons_@hd @lb4) (Prims.Cons_@hd (Prims.Cons_@tl @lb4))))
           (FStar.OrdSet.sorted.fuel_instrumented
            @u0
            @x1
            @x2
            (Prims.Cons
             U_zero
             @x1
             (Prims.Cons_@hd (Prims.Cons_@tl @lb4))
             (Prims.Cons_@tl (Prims.Cons_@tl @lb4)))))
          Tm_unit))))))
    :weight 0
    :pattern ((FStar.OrdSet.sorted.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.OrdSet.sorted.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.sorted.fuel_instrumented))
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
; haseq for Tm_refine_396f98c83cb1d3d9b33fff075268c0f7
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,18-19,40); use=FStar.OrdSet.fst(19,18-19,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (Prims.list U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1))))
    :qid haseqTm_refine_396f98c83cb1d3d9b33fff075268c0f7))
  :named haseqTm_refine_396f98c83cb1d3d9b33fff075268c0f7))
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
; haseq for Tm_refine_ab7002f28034b3367f374997a0b53d50
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,22-23,61); use=FStar.OrdSet.fsti(23,22-23,61)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0)))
     (Valid (Prims.hasEq U_zero (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0))))
    :qid haseqTm_refine_ab7002f28034b3367f374997a0b53d50))
  :named haseqTm_refine_ab7002f28034b3367f374997a0b53d50))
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
; haseq for Tm_refine_f360832bc8ab26c0c0b0547e2b675640
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1))))
    :qid haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
; interpretation_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x4))
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x4) @x0)))
      (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x0))))
    :pattern ((ApplyTT (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
  :named interpretation_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
; interpretation_Tm_abs_41df18bdc27f65559c03246730a77806
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_41df18bdc27f65559c03246730a77806))
  :named interpretation_Tm_abs_41df18bdc27f65559c03246730a77806))
; interpretation_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x0))
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x0) @x3)))
      (Prims.b2t (Prims.op_Equality @x1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
  :named interpretation_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
; interpretation_Tm_abs_5095a085bf07aa102711fdc794a10d40
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_5095a085bf07aa102711fdc794a10d40))
  :named interpretation_Tm_abs_5095a085bf07aa102711fdc794a10d40))
; interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,15-20,52); use=FStar.OrdSet.fsti(20,15-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
  :named interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
; interpretation_Tm_abs_899358da1b845bf0f36f70489dce0c1b
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x1 @x2 @x3) @x0)
     (Prims.l_or
      (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x0))
      (Prims.b2t (ApplyTT (ApplyTT @x2 @x0) @x3))))
    :pattern ((ApplyTT (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
  :named interpretation_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
; interpretation_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
  :named interpretation_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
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
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,19); use=FStar.OrdSet.fsti(18,33-19,16)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,18-18,51); use=FStar.OrdSet.fsti(18,33-18,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,4-20,53); use=FStar.OrdSet.fsti(20,4-20,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(20,4-20,53); use=FStar.OrdSet.fsti(20,4-20,53)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x2 @x0)
         (HasType @x3 @x0)
         (HasType @x4 @x0)
         ;; def=FStar.OrdSet.fsti(20,22-20,29); use=FStar.OrdSet.fsti(20,22-20,29)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
         ;; def=FStar.OrdSet.fsti(20,33-20,40); use=FStar.OrdSet.fsti(20,33-20,40)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x4)))
        ;; def=FStar.OrdSet.fsti(20,45-20,52); use=FStar.OrdSet.fsti(20,45-20,52)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x4)))
       :qid l_quant_interp_13290f8ff6f17469666d3a46827e1429.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1))))
    :qid l_quant_interp_13290f8ff6f17469666d3a46827e1429))
  :named l_quant_interp_13290f8ff6f17469666d3a46827e1429))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,3-19,52); use=FStar.OrdSet.fsti(19,3-19,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(19,3-19,52); use=FStar.OrdSet.fsti(19,3-19,52)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x2 @x0)
         (HasType @x3 @x0)
         ;; def=FStar.OrdSet.fsti(19,19-19,26); use=FStar.OrdSet.fsti(19,19-19,26)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
         ;; def=FStar.OrdSet.fsti(19,30-19,37); use=FStar.OrdSet.fsti(19,30-19,37)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2)))
        ;; def=FStar.OrdSet.fsti(19,44-19,51); use=FStar.OrdSet.fsti(19,44-19,51)
        (= @x2 @x3))
       :qid l_quant_interp_749e2d4583c67c9a1e1aafd52ed0e018.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1))))
    :qid l_quant_interp_749e2d4583c67c9a1e1aafd52ed0e018))
  :named l_quant_interp_749e2d4583c67c9a1e1aafd52ed0e018))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,4-21,38); use=FStar.OrdSet.fsti(21,4-21,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(21,4-21,38); use=FStar.OrdSet.fsti(21,4-21,38)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and (HasType @x2 @x0) (HasType @x3 @x0))
        ;; def=FStar.OrdSet.fsti(21,19-21,37); use=FStar.OrdSet.fsti(21,19-21,37)
        (or
         ;; def=FStar.OrdSet.fsti(21,19-21,26); use=FStar.OrdSet.fsti(21,19-21,26)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
         ;; def=FStar.OrdSet.fsti(21,30-21,37); use=FStar.OrdSet.fsti(21,30-21,37)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2))))
       :qid l_quant_interp_b0b7cd010609c2ecc697c95c1195ce87.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1))))
    :qid l_quant_interp_b0b7cd010609c2ecc697c95c1195ce87))
  :named l_quant_interp_b0b7cd010609c2ecc697c95c1195ce87))
; Lemma: FStar.OrdSet.hasEq_ordset
;;; Fact-ids: Name FStar.OrdSet.hasEq_ordset; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     ;; def=FStar.OrdSet.fsti(34,38-34,58); use=FStar.OrdSet.fst(21,4-21,16)
     (Valid
      ;; def=FStar.OrdSet.fsti(34,38-34,58); use=FStar.OrdSet.fst(21,4-21,16)
      (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))
    :qid lemma_FStar.OrdSet.hasEq_ordset))
  :named lemma_FStar.OrdSet.hasEq_ordset))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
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
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,18-19,40); use=FStar.OrdSet.fst(19,18-19,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero @x2))
      ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(19,29-19,39)
      (BoxBool_proj_0 (FStar.OrdSet.sorted @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
  :named refinement_interpretation_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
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
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,22-23,61); use=FStar.OrdSet.fsti(23,22-23,61)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x2))
      ;; def=FStar.OrdSet.fsti(23,45-23,60); use=FStar.OrdSet.fsti(23,45-23,60)
      (Valid
       ;; def=FStar.OrdSet.fsti(23,45-23,60); use=FStar.OrdSet.fsti(23,45-23,60)
       (FStar.OrdSet.total_order @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x2)))
    :qid refinement_interpretation_Tm_refine_ab7002f28034b3367f374997a0b53d50))
  :named refinement_interpretation_Tm_refine_ab7002f28034b3367f374997a0b53d50))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,18-19,40); use=FStar.OrdSet.fst(19,18-19,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_396f98c83cb1d3d9b33fff075268c0f7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
  :named refinement_kinding_Tm_refine_396f98c83cb1d3d9b33fff075268c0f7))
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
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,22-23,61); use=FStar.OrdSet.fsti(23,22-23,61)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ab7002f28034b3367f374997a0b53d50))
  :named refinement_kinding_Tm_refine_ab7002f28034b3367f374997a0b53d50))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (Prims.list U_zero @x1)))
     (HasType (FStar.OrdSet.sorted.fuel_instrumented @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.OrdSet.sorted.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.sorted.fuel_instrumented))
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
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,5-23,8); use=FStar.OrdSet.fsti(23,5-23,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.OrdSet.cmp @x0) (Tm_type U_zero)))
    :pattern ((FStar.OrdSet.cmp @x0))
    :qid typing_FStar.OrdSet.cmp))
  :named typing_FStar.OrdSet.cmp))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(19,5-19,11); use=FStar.OrdSet.fst(19,5-19,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     (HasType (FStar.OrdSet.ordset @x0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.OrdSet.ordset @x0 @x1))
    :qid typing_FStar.OrdSet.ordset))
  :named typing_FStar.OrdSet.ordset))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.sorted; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(25,8-25,14); use=FStar.OrdSet.fsti(25,8-25,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Prims.list U_zero @x0)))
     (HasType (FStar.OrdSet.sorted @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.OrdSet.sorted @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.sorted))
  :named typing_FStar.OrdSet.sorted))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(18,5-18,16); use=FStar.OrdSet.fsti(18,5-18,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0)))
     (HasType (FStar.OrdSet.total_order @x0 @x1) Prims.prop))
    :pattern ((FStar.OrdSet.total_order @x0 @x1))
    :qid typing_FStar.OrdSet.total_order))
  :named typing_FStar.OrdSet.total_order))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__tl))
  :named typing_Prims.__proj__Cons__item__tl))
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
; typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x0 @x1 @x2 @x3)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
  :named typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
; typing_Tm_abs_41df18bdc27f65559c03246730a77806
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,18-20,52); use=FStar.OrdSet.fsti(20,18-20,52)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_41df18bdc27f65559c03246730a77806 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_41df18bdc27f65559c03246730a77806 @x0 @x1 @x2))
    :qid typing_Tm_abs_41df18bdc27f65559c03246730a77806))
  :named typing_Tm_abs_41df18bdc27f65559c03246730a77806))
; typing_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 @x0 @x1 @x2))
    :qid typing_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
  :named typing_Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9))
; typing_Tm_abs_5095a085bf07aa102711fdc794a10d40
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_5095a085bf07aa102711fdc794a10d40 @x0 @x1))
    :qid typing_Tm_abs_5095a085bf07aa102711fdc794a10d40))
  :named typing_Tm_abs_5095a085bf07aa102711fdc794a10d40))
; typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(20,15-20,52); use=FStar.OrdSet.fsti(20,15-20,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1))
    :qid typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
  :named typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
; typing_Tm_abs_899358da1b845bf0f36f70489dce0c1b
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(21,15-21,37); use=FStar.OrdSet.fsti(21,15-21,37)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_899358da1b845bf0f36f70489dce0c1b @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_899358da1b845bf0f36f70489dce0c1b @x0 @x1 @x2))
    :qid typing_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
  :named typing_Tm_abs_899358da1b845bf0f36f70489dce0c1b))
; typing_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857
;;; Fact-ids: Name FStar.OrdSet.total_order; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(19,14-19,51); use=FStar.OrdSet.fsti(19,14-19,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 @x0 @x1))
    :qid typing_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
  :named typing_Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857))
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
; t : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp t (FStar.OrdSet.cmp t)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; p : _: FStar.OrdSet.ordset t f -> Prims.prop (_: FStar.OrdSet.ordset t f -> Prims.prop)
(declare-fun x_886d3cbe27867960c654f5aca5534fb2_2 () Term)
; _: ordset t f -> prop
(declare-fun Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44 () Term)
; kinding_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44 (Tm_type U_zero))
  :named kinding_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,33-30,51); use=FStar.OrdSet.fst(30,33-30,51)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44))
  :named FStar.OrdSet_pre_typing_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44))
; interpretation_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,33-30,51); use=FStar.OrdSet.fst(30,33-30,51)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44)
     (and
      ;; def=FStar.OrdSet.fst(30,33-30,51); use=FStar.OrdSet.fst(30,33-30,51)
      (forall ((@x1 Term))
       (! (implies
         (HasType
          @x1
          (FStar.OrdSet.ordset
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44))
    :qid FStar.OrdSet_interpretation_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44))
  :named FStar.OrdSet_interpretation_Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44))
; binder_x_886d3cbe27867960c654f5aca5534fb2_2
;;; Fact-ids: 
(assert
 (! (HasType x_886d3cbe27867960c654f5aca5534fb2_2 Tm_arrow_c9fa33be5b36f2792ce14c2b5e38fe44)
  :named binder_x_886d3cbe27867960c654f5aca5534fb2_2))
; x : FStar.OrdSet.ordset t f (FStar.OrdSet.ordset t f)
(declare-fun x_3963c708585e84be8cb36ae94c32dace_3 () Term)
; binder_x_3963c708585e84be8cb36ae94c32dace_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3963c708585e84be8cb36ae94c32dace_3
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))
  :named binder_x_3963c708585e84be8cb36ae94c32dace_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.OrdSet.base_induction (Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.OrdSet.base_induction@tok () Term)
(declare-fun label_14 () Bool)
(declare-fun label_13 () Bool)
(declare-fun label_12 () Bool)
(declare-fun label_11 () Bool)
(declare-fun label_10 () Bool)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_2a5df9228b861f1f70e7e27d9e54810d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_2a5df9228b861f1f70e7e27d9e54810d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2a5df9228b861f1f70e7e27d9e54810d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(32,44-32,51); use=FStar.OrdSet.fst(35,2-38,42)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d))
    :qid refinement_interpretation_Tm_refine_2a5df9228b861f1f70e7e27d9e54810d))
  :named refinement_interpretation_Tm_refine_2a5df9228b861f1f70e7e27d9e54810d))
; haseq for Tm_refine_2a5df9228b861f1f70e7e27d9e54810d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2a5df9228b861f1f70e7e27d9e54810d))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_2a5df9228b861f1f70e7e27d9e54810d))

(declare-fun Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_8ef5587a6264fd81b0d3cac747e5a773_1))
      ;; def=FStar.OrdSet.fst(31,43-31,69); use=FStar.OrdSet.fst(35,2-38,42)
      (<
       (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))
       (BoxInt_proj_0 (BoxInt 2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae))
    :qid refinement_interpretation_Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae))
  :named refinement_interpretation_Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae))
; haseq for Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))))
  :named haseqTm_refine_8dec99c8d9ce4855098e4ac3f8d51bae))






; l: ordset t f {List.Tot.Base.length l < 2} -> Prims.GTot prop
(declare-fun Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9 () Term)
; kinding_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9 (Tm_type U_zero))
  :named kinding_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9))
  :named FStar.OrdSet_pre_typing_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9))
; interpretation_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9)
     (and
      ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(35,2-38,42)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9))
    :qid FStar.OrdSet_interpretation_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9))
  :named FStar.OrdSet_interpretation_Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9))
(declare-fun Tm_abs_8f86803bef77d75781dc00799c2dccfc () Term)
; typing_Tm_abs_8f86803bef77d75781dc00799c2dccfc
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_8f86803bef77d75781dc00799c2dccfc Tm_arrow_b44d08dd340b0e00ba1bd685cce04eb9)
  :named typing_Tm_abs_8f86803bef77d75781dc00799c2dccfc))
; interpretation_Tm_abs_8f86803bef77d75781dc00799c2dccfc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_8f86803bef77d75781dc00799c2dccfc @x0)
     (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x0))
    :pattern ((ApplyTT Tm_abs_8f86803bef77d75781dc00799c2dccfc @x0))
    :qid interpretation_Tm_abs_8f86803bef77d75781dc00799c2dccfc))
  :named interpretation_Tm_abs_8f86803bef77d75781dc00799c2dccfc))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! (iff
   (Valid
    (Prims.l_Forall
     U_zero
     Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae
     Tm_abs_8f86803bef77d75781dc00799c2dccfc))
   ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(35,2-38,42)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae)
      ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
      (Valid
       ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
       (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x0)))
     :qid l_quant_interp_507ed398ae803d6cc9bbbb21bc00be79)))
  :named l_quant_interp_507ed398ae803d6cc9bbbb21bc00be79))



; l: ordset t f {Cons? l} -> Prims.GTot prop
(declare-fun Tm_arrow_dd8583ebf2ac90e00a78048cd804f549 () Term)
; kinding_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_dd8583ebf2ac90e00a78048cd804f549 (Tm_type U_zero))
  :named kinding_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_dd8583ebf2ac90e00a78048cd804f549)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_dd8583ebf2ac90e00a78048cd804f549))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549))
  :named FStar.OrdSet_pre_typing_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549))
; interpretation_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_dd8583ebf2ac90e00a78048cd804f549)
     (and
      ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(35,2-38,42)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_dd8583ebf2ac90e00a78048cd804f549))
    :qid FStar.OrdSet_interpretation_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549))
  :named FStar.OrdSet_interpretation_Tm_arrow_dd8583ebf2ac90e00a78048cd804f549))
(declare-fun Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4 () Term)
; typing_Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4 Tm_arrow_dd8583ebf2ac90e00a78048cd804f549)
  :named typing_Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4))
; interpretation_Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(35,2-38,42)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4 @x0)
     (Prims.l_imp
      (ApplyTT
       x_886d3cbe27867960c654f5aca5534fb2_2
       (Prims.__proj__Cons__item__tl U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x0))
      (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x0)))
    :pattern ((ApplyTT Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4 @x0))
    :qid interpretation_Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4))
  :named interpretation_Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! (iff
   (Valid
    (Prims.l_Forall
     U_zero
     Tm_refine_2a5df9228b861f1f70e7e27d9e54810d
     Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4))
   ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(35,2-38,42)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
       ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(35,2-38,42)
       (Valid
        ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(35,2-38,42)
        (ApplyTT
         x_886d3cbe27867960c654f5aca5534fb2_2
         (Prims.__proj__Cons__item__tl U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x0))))
      ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(35,2-38,42)
      (Valid
       ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(35,2-38,42)
       (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x0)))
     :qid l_quant_interp_30b007419c122b986c0e8e32ceb7403c)))
  :named l_quant_interp_30b007419c122b986c0e8e32ceb7403c))


(declare-fun Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(38,29-38,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b)
     (and
      (HasTypeFuel @u0 @x1 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(38,29-38,31)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b))
    :qid refinement_interpretation_Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b))
  :named refinement_interpretation_Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b))
; haseq for Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b))
   (Valid (Prims.hasEq U_zero (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_ef7f5d10ecbb1ebc174154064e22f59b))


; Encoding query formula : ((forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) ==>
;   (forall (l: FStar.OrdSet.ordset t f {Cons? l}).
;       (FStar.OrdSet.sorted f l /\ Cons? l ==> Cons? l) /\
;       (forall (any_result: l: FStar.OrdSet.ordset t f {Cons? l}).
;           l == any_result ==>
;           (forall (any_result: Prims.list t). l.tl == any_result ==> FStar.OrdSet.sorted f l.tl)))) /\
; (forall (any_result: Prims.prop).
;     (forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) /\
;     (forall (l: FStar.OrdSet.ordset t f {Cons? l}). p l.tl ==> p l) ==
;     any_result ==>
;     (forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) ==>
;     (forall (l: FStar.OrdSet.ordset t f {Cons? l}).
;         (FStar.OrdSet.sorted f l /\ Cons? l ==> Cons? l) /\
;         (forall (any_result: l: FStar.OrdSet.ordset t f {Cons? l}).
;             l == any_result ==>
;             (forall (any_result: Prims.list t). l.tl == any_result ==> FStar.OrdSet.sorted f l.tl)))
; ) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) /\
;     (forall (l: FStar.OrdSet.ordset t f {Cons? l}). p l.tl ==> p l) /\
;     (forall (pure_result: Prims.unit). p x ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (FStar.List.Tot.Base.length x < 2 == true ==>
;           (forall (any_result: Prims.unit). k any_result)) /\
;         (~(FStar.List.Tot.Base.length x < 2 = true) ==>
;           (forall (b: Prims.bool).
;               FStar.List.Tot.Base.length x < 2 == b ==>
;               (~(Cons? x) ==> Prims.l_False) /\
;               (forall (b: t) (b: Prims.list t).
;                   x == b :: b ==>
;                   FStar.OrdSet.sorted f b /\
;                   FStar.List.Tot.Base.length b << FStar.List.Tot.Base.length x /\
;                   (forall (any_result: Prims.list t).
;                       b == any_result ==>
;                       (forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) /\
;                       (forall (l: FStar.OrdSet.ordset t f {Cons? l}). p l.tl ==> p l) /\
;                       (forall (pure_result: Prims.unit).
;                           p b ==>
;                           Cons? (b :: b) /\
;                           (forall (return_val: _: Prims.list t {Cons? _}).
;                               return_val == b :: b ==>
;                               (forall (any_result: Prims.list t).
;                                   (b :: b).tl == any_result ==>
;                                   FStar.OrdSet.sorted f (b :: b).tl /\
;                                   (forall (return_val: FStar.OrdSet.ordset t f).
;                                       return_val == (b :: b).tl ==>
;                                       (b :: b).tl == return_val ==>
;                                       (forall (any_result: Prims.prop).
;                                           p (b :: b).tl == any_result ==>
;                                           p (b :: b).tl /\
;                                           (forall (pure_result: Prims.unit).
;                                               p (b :: b).tl ==> k pure_result))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec base_induction’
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
   ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
   (and
    (implies
     ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(35,2-38,42)
     (forall ((@x0 Term))
      (! (implies
        (HasType @x0 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae)
        ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
        (Valid
         ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
         (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x0)))
       :qid @query))
     ;; def=FStar.OrdSet.fst(31,20-32,78); use=FStar.OrdSet.fst(35,2-38,42)
     (forall ((@x0 Term))
      (! (implies
        (HasType @x0 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
        ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(35,2-38,42)
        (and
         (implies
          ;; def=FStar.OrdSet.fst(19,29-32,51); use=FStar.OrdSet.fst(35,2-38,42)
          (and
           ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(35,2-38,42)
           (BoxBool_proj_0
            (FStar.OrdSet.sorted
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1
             @x0))
           ;; def=FStar.OrdSet.fst(32,44-32,51); use=FStar.OrdSet.fst(35,2-38,42)
           (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x0)))
          ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(32,67-32,68)
          (or
           label_1
           ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(35,2-38,42)
           (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x0))))
         ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
         (forall ((@x1 Term))
          (! (implies
            (and
             (HasType @x1 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
             ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(35,2-38,42)
             (= @x0 @x1))
            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                ;; def=FStar.OrdSet.fst(30,33-32,69); use=FStar.OrdSet.fst(35,2-38,42)
                (=
                 (Prims.__proj__Cons__item__tl U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x0)
                 @x2))
               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(32,57-32,69)
               (or
                label_2
                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(35,2-38,42)
                (BoxBool_proj_0
                 (FStar.OrdSet.sorted
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  (Prims.__proj__Cons__item__tl U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x0)))))
              :qid @query.3)))
           :qid @query.2))))
       :qid @query.1)))
    ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.prop)
        ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.OrdSet.fst(35,2-38,42)
        (=
         (Prims.l_and
          (Prims.l_Forall
           U_zero
           Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae
           Tm_abs_8f86803bef77d75781dc00799c2dccfc)
          (Prims.l_Forall
           U_zero
           Tm_refine_2a5df9228b861f1f70e7e27d9e54810d
           Tm_abs_d10a71ae7f8718ccf4a37d6bf5fc58b4))
         @x0)
        ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(35,2-38,42)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae)
           ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
           (Valid
            ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
            (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x1)))
          :qid @query.5)))
       ;; def=FStar.OrdSet.fst(31,4-31,9); use=FStar.OrdSet.fst(35,2-38,42)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
          ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(35,2-38,42)
          (and
           (implies
            ;; def=FStar.OrdSet.fst(19,29-32,51); use=FStar.OrdSet.fst(35,2-38,42)
            (and
             ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(35,2-38,42)
             (BoxBool_proj_0
              (FStar.OrdSet.sorted
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               @x1))
             ;; def=FStar.OrdSet.fst(32,44-32,51); use=FStar.OrdSet.fst(35,2-38,42)
             (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)))
            ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(32,67-32,68)
            (or
             label_3
             ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(35,2-38,42)
             (BoxBool_proj_0 (Prims.uu___is_Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
               ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(35,2-38,42)
               (= @x1 @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                  ;; def=FStar.OrdSet.fst(30,33-32,69); use=FStar.OrdSet.fst(35,2-38,42)
                  (=
                   (Prims.__proj__Cons__item__tl U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
                   @x3))
                 ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(31,4-31,9)
                 (or
                  label_4
                  ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(35,2-38,42)
                  (BoxBool_proj_0
                   (FStar.OrdSet.sorted
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                    (Prims.__proj__Cons__item__tl U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)))))
                :qid @query.8)))
             :qid @query.7))))
         :qid @query.6)))
      :qid @query.4))
    ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(35,2-38,42)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(35,2-38,42)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae)
           ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
           (Valid
            ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(35,2-38,42)
            (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x1)))
          :qid @query.10))
        ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(35,2-38,42)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
            ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(35,2-38,42)
            (Valid
             ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(35,2-38,42)
             (ApplyTT
              x_886d3cbe27867960c654f5aca5534fb2_2
              (Prims.__proj__Cons__item__tl U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))))
           ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(35,2-38,42)
           (Valid
            ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(35,2-38,42)
            (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x1)))
          :qid @query.11))
        ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(35,2-38,42)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_5 (HasType @x1 Prims.unit))
            ;; def=FStar.OrdSet.fst(33,19-33,22); use=FStar.OrdSet.fst(35,2-38,42)
            (or
             label_6
             ;; def=FStar.OrdSet.fst(33,19-33,22); use=FStar.OrdSet.fst(35,2-38,42)
             (Valid
              ;; def=FStar.OrdSet.fst(33,19-33,22); use=FStar.OrdSet.fst(35,2-38,42)
              (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 x_3963c708585e84be8cb36ae94c32dace_3))))
           ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(35,2-38,42)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(35,2-38,42)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(35,2-38,42)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(35,2-38,42)
             (ApplyTT @x0 @x1)))
          :qid @query.12)))
       ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(35,2-38,42)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(35,2-38,42)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(35,2-38,42)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(35,2-38,42)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(35,2-38,42)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(35,2-38,42)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.14)))
          ;; def=Prims.fst(355,2-355,39); use=FStar.OrdSet.fst(35,2-38,42)
          (and
           (implies
            ;; def=FStar.OrdSet.fst(35,5-35,31); use=FStar.OrdSet.fst(35,5-35,31)
            (=
             (Prims.op_LessThan
              (FStar.List.Tot.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_3963c708585e84be8cb36ae94c32dace_3)
              (BoxInt 2))
             (BoxBool true))
            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(35,2-38,42)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(35,2-38,42)
                (ApplyTT @x1 @x2)))
              :qid @query.15)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(35,2-38,42)
            (not
             ;; def=FStar.OrdSet.fst(35,5-35,31); use=FStar.OrdSet.fst(35,5-35,31)
             (=
              (Prims.op_LessThan
               (FStar.List.Tot.Base.length
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_3963c708585e84be8cb36ae94c32dace_3)
               (BoxInt 2))
              (BoxBool true)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(35,2-38,42)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.bool)
                ;; def=FStar.OrdSet.fst(35,5-38,42); use=FStar.OrdSet.fst(35,5-38,42)
                (=
                 (Prims.op_LessThan
                  (FStar.List.Tot.Base.length
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_3963c708585e84be8cb36ae94c32dace_3)
                  (BoxInt 2))
                 @x2))
               ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(35,2-38,42)
               (and
                (implies
                 ;; def=FStar.OrdSet.fst(30,54-30,55); use=FStar.OrdSet.fst(36,13-36,14)
                 (not
                  ;; def=FStar.OrdSet.fst(30,54-30,55); use=FStar.OrdSet.fst(36,13-36,14)
                  (BoxBool_proj_0
                   (Prims.uu___is_Cons
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_3963c708585e84be8cb36ae94c32dace_3)))
                 label_7)
                ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(35,2-38,42)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 x_9cd1733a5204f989dbb2f01d5984df93_0)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(35,2-38,42)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                       ;; def=FStar.OrdSet.fst(30,54-37,10); use=FStar.OrdSet.fst(36,13-37,10)
                       (=
                        x_3963c708585e84be8cb36ae94c32dace_3
                        (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x4)))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(35,2-38,42)
                      (and
                       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(37,31-37,33)
                       (or
                        label_8
                        ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(37,31-37,33)
                        (BoxBool_proj_0
                         (FStar.OrdSet.sorted
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_8ef5587a6264fd81b0d3cac747e5a773_1
                          @x4)))
                       ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(37,31-37,33)
                       (or
                        label_9
                        ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(37,31-37,33)
                        (Valid
                         ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(37,31-37,33)
                         (Prims.precedes
                          U_zero
                          U_zero
                          Prims.nat
                          Prims.nat
                          (FStar.List.Tot.Base.length
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           @x4)
                          (FStar.List.Tot.Base.length
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_3963c708585e84be8cb36ae94c32dace_3))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                           ;; def=FStar.OrdSet.fst(30,54-37,10); use=FStar.OrdSet.fst(35,2-38,42)
                           (= @x4 @x5))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.OrdSet.fst(37,14-37,28)
                          (and
                           ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(37,14-37,28)
                           (forall ((@x6 Term))
                            (! (implies
                              (HasType @x6 Tm_refine_8dec99c8d9ce4855098e4ac3f8d51bae)
                              ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(37,14-37,28)
                              (or
                               label_10
                               ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(37,14-37,28)
                               (Valid
                                ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(37,14-37,28)
                                (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x6))))
                             :qid @query.20))
                           ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(37,14-37,28)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Tm_refine_2a5df9228b861f1f70e7e27d9e54810d)
                               ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(37,14-37,28)
                               (Valid
                                ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(37,14-37,28)
                                (ApplyTT
                                 x_886d3cbe27867960c654f5aca5534fb2_2
                                 (Prims.__proj__Cons__item__tl
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  @x6))))
                              ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(37,14-37,28)
                              (or
                               label_11
                               ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(37,14-37,28)
                               (Valid
                                ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(37,14-37,28)
                                (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x6))))
                             :qid @query.21))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(37,14-37,28)
                           (forall ((@x6 Term))
                            (! (implies
                              (and
                               (HasType @x6 Prims.unit)
                               ;; def=FStar.OrdSet.fst(33,19-33,22); use=FStar.OrdSet.fst(37,14-37,28)
                               (Valid
                                ;; def=FStar.OrdSet.fst(33,19-33,22); use=FStar.OrdSet.fst(37,14-37,28)
                                (ApplyTT x_886d3cbe27867960c654f5aca5534fb2_2 @x4)))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(35,2-38,42)
                              (and
                               ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(38,32-38,40)
                               (or
                                label_12
                                ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(38,32-38,40)
                                (BoxBool_proj_0
                                 (Prims.uu___is_Cons
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x4))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(35,2-38,42)
                               (forall ((@x7 Term))
                                (! (implies
                                  (and
                                   (HasType @x7 Tm_refine_ef7f5d10ecbb1ebc174154064e22f59b)
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(35,2-38,42)
                                   (=
                                    @x7
                                    (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x3 @x4)))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x8
                                       (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                                      ;; def=FStar.OrdSet.fst(30,33-38,41); use=FStar.OrdSet.fst(38,20-38,41)
                                      (=
                                       (Prims.__proj__Cons__item__tl
                                        U_zero
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        (Prims.Cons
                                         U_zero
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         @x3
                                         @x4))
                                       @x8))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(35,2-38,42)
                                     (and
                                      ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(38,22-38,41)
                                      (or
                                       label_13
                                       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(38,22-38,41)
                                       (BoxBool_proj_0
                                        (FStar.OrdSet.sorted
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_8ef5587a6264fd81b0d3cac747e5a773_1
                                         (Prims.__proj__Cons__item__tl
                                          U_zero
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          (Prims.Cons
                                           U_zero
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           @x3
                                           @x4)))))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(35,2-38,42)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x9
                                           (FStar.OrdSet.ordset
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            x_8ef5587a6264fd81b0d3cac747e5a773_1))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(35,2-38,42)
                                          (=
                                           @x9
                                           (Prims.__proj__Cons__item__tl
                                            U_zero
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            (Prims.Cons
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             @x3
                                             @x4)))
                                          ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(35,2-38,42)
                                          (=
                                           (Prims.__proj__Cons__item__tl
                                            U_zero
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            (Prims.Cons
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             @x3
                                             @x4))
                                           @x9))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(35,2-38,42)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 Prims.prop)
                                             ;; def=Prims.fst(620,13-620,14); use=FStar.OrdSet.fst(35,2-38,42)
                                             (=
                                              (ApplyTT
                                               x_886d3cbe27867960c654f5aca5534fb2_2
                                               (Prims.__proj__Cons__item__tl
                                                U_zero
                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                (Prims.Cons
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 @x3
                                                 @x4)))
                                              @x10))
                                            ;; def=Prims.fst(409,29-409,97); use=FStar.OrdSet.fst(38,12-38,18)
                                            (and
                                             ;; def=FStar.OrdSet.fst(38,19-38,42); use=FStar.OrdSet.fst(38,12-38,18)
                                             (or
                                              label_14
                                              ;; def=FStar.OrdSet.fst(38,19-38,42); use=FStar.OrdSet.fst(38,12-38,18)
                                              (Valid
                                               ;; def=FStar.OrdSet.fst(38,19-38,42); use=FStar.OrdSet.fst(38,12-38,18)
                                               (ApplyTT
                                                x_886d3cbe27867960c654f5aca5534fb2_2
                                                (Prims.__proj__Cons__item__tl
                                                 U_zero
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 (Prims.Cons
                                                  U_zero
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  @x3
                                                  @x4)))))
                                             ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(38,12-38,18)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x11 Prims.unit)
                                                 ;; def=FStar.OrdSet.fst(38,19-38,42); use=FStar.OrdSet.fst(38,12-38,18)
                                                 (Valid
                                                  ;; def=FStar.OrdSet.fst(38,19-38,42); use=FStar.OrdSet.fst(38,12-38,18)
                                                  (ApplyTT
                                                   x_886d3cbe27867960c654f5aca5534fb2_2
                                                   (Prims.__proj__Cons__item__tl
                                                    U_zero
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    (Prims.Cons
                                                     U_zero
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                     @x3
                                                     @x4)))))
                                                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(38,12-38,18)
                                                (Valid
                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(38,12-38,18)
                                                 (ApplyTT @x1 @x11)))
                                               :qid @query.27))))
                                           :qid @query.26)))
                                        :qid @query.25))))
                                    :qid @query.24)))
                                 :qid @query.23))))
                             :qid @query.22))))
                         :qid @query.19))))
                     :qid @query.18)))
                  :qid @query.17))))
              :qid @query.16)))))
         :qid @query.13)))
      :qid @query.9))))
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
(echo "label_14")
(echo "label_13")
(echo "label_12")
(echo "label_11")
(echo "label_10")
(echo "label_9")
(echo "label_8")
(echo "label_7")
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.base_induction, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: ordset t f -> prop
(declare-fun Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 (Term Term) Term)
; kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,33-30,51); use=FStar.OrdSet.fst(30,33-30,51)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named kinding_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,33-30,51); use=FStar.OrdSet.fst(30,33-30,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x2 @x3)))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named FStar.OrdSet_pre_typing_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
; interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,33-30,51); use=FStar.OrdSet.fst(30,33-30,51)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x1 @x2))
     (and
      ;; def=FStar.OrdSet.fst(30,33-30,51); use=FStar.OrdSet.fst(30,33-30,51)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x1 @x2)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))
  :named FStar.OrdSet_interpretation_Tm_arrow_9d2dc68f089e599ad69ce3152d5af924))

(declare-fun Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,54-38,42); use=FStar.OrdSet.fst(30,54-38,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb))
  :named refinement_kinding_Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,54-38,42); use=FStar.OrdSet.fst(30,54-38,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x5))
      ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(35,2-38,42)
      ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(35,2-38,42)
      (Valid
       ;; def=FStar.OrdSet.fst(35,2-38,42); use=FStar.OrdSet.fst(35,2-38,42)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.List.Tot.Base.length U_zero @x2 @x1)
        (FStar.List.Tot.Base.length U_zero @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb))
  :named refinement_interpretation_Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb))
; haseq for Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(30,54-38,42); use=FStar.OrdSet.fst(30,54-38,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb))
  :named haseqTm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb))
(declare-fun Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(32,29-32,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_kinding_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(32,29-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(32,44-32,51); use=FStar.OrdSet.fst(32,44-32,51)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named refinement_interpretation_Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
; haseq for Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(32,29-32,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))))
    :qid haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))
  :named haseqTm_refine_e481ca8d8b9973f513aef71e0d3bbcb9))

(declare-fun Tm_refine_f1a55423107c76745f63d330794be43d (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(31,28-31,71)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_f1a55423107c76745f63d330794be43d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f1a55423107c76745f63d330794be43d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f1a55423107c76745f63d330794be43d))
  :named refinement_kinding_Tm_refine_f1a55423107c76745f63d330794be43d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(31,28-31,71)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f1a55423107c76745f63d330794be43d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(31,43-31,69); use=FStar.OrdSet.fst(31,43-31,69)
      (< (BoxInt_proj_0 (FStar.List.Tot.Base.length U_zero @x2 @x1)) (BoxInt_proj_0 (BoxInt 2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f1a55423107c76745f63d330794be43d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_f1a55423107c76745f63d330794be43d))
  :named refinement_interpretation_Tm_refine_f1a55423107c76745f63d330794be43d))
; haseq for Tm_refine_f1a55423107c76745f63d330794be43d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(31,28-31,71)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f1a55423107c76745f63d330794be43d @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f1a55423107c76745f63d330794be43d @x0 @x1))))
    :qid haseqTm_refine_f1a55423107c76745f63d330794be43d))
  :named haseqTm_refine_f1a55423107c76745f63d330794be43d))






; l: ordset t f {List.Tot.Base.length l < 2} -> Prims.GTot prop
(declare-fun Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 (Term Term) Term)
; kinding_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(31,28-31,71)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4))
  :named kinding_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(31,28-31,71)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 @x2 @x3)))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4))
  :named FStar.OrdSet_pre_typing_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4))
; interpretation_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(31,28-31,71)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 @x1 @x2))
     (and
      ;; def=FStar.OrdSet.fst(31,28-31,71); use=FStar.OrdSet.fst(31,28-31,71)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_f1a55423107c76745f63d330794be43d @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 @x1 @x2)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4))
  :named FStar.OrdSet_interpretation_Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4))
(declare-fun Tm_abs_47af65137cdf3b7ab48958fc91875ea1 (Term Term Term) Term)
; typing_Tm_abs_47af65137cdf3b7ab48958fc91875ea1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(31,20-31,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_47af65137cdf3b7ab48958fc91875ea1 @x0 @x1 @x2)
     (Tm_arrow_7d273f9a8b00ec870231a8325ddc07a4 @x0 @x1))
    :pattern ((Tm_abs_47af65137cdf3b7ab48958fc91875ea1 @x0 @x1 @x2))
    :qid typing_Tm_abs_47af65137cdf3b7ab48958fc91875ea1))
  :named typing_Tm_abs_47af65137cdf3b7ab48958fc91875ea1))
; interpretation_Tm_abs_47af65137cdf3b7ab48958fc91875ea1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(31,20-31,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_47af65137cdf3b7ab48958fc91875ea1 @x1 @x2 @x3) @x0) (ApplyTT @x3 @x0))
    :pattern ((ApplyTT (Tm_abs_47af65137cdf3b7ab48958fc91875ea1 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_47af65137cdf3b7ab48958fc91875ea1))
  :named interpretation_Tm_abs_47af65137cdf3b7ab48958fc91875ea1))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(31,20-31,77)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_f1a55423107c76745f63d330794be43d @x0 @x1)
       (Tm_abs_47af65137cdf3b7ab48958fc91875ea1 @x0 @x1 @x2)))
     ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(31,20-31,77)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 (Tm_refine_f1a55423107c76745f63d330794be43d @x0 @x1))
        ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(31,73-31,76)
        (Valid
         ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(31,73-31,76)
         (ApplyTT @x2 @x3)))
       :qid l_quant_interp_7c905ba1986d1fb9b7af7079daaea0b3.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_f1a55423107c76745f63d330794be43d @x0 @x1)
        (Tm_abs_47af65137cdf3b7ab48958fc91875ea1 @x0 @x1 @x2))))
    :qid l_quant_interp_7c905ba1986d1fb9b7af7079daaea0b3))
  :named l_quant_interp_7c905ba1986d1fb9b7af7079daaea0b3))



; l: ordset t f {Cons? l} -> Prims.GTot prop
(declare-fun Tm_arrow_dcaed8350e33e652d51b87a07f7eddae (Term Term) Term)
; kinding_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(32,29-32,53)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_dcaed8350e33e652d51b87a07f7eddae @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_dcaed8350e33e652d51b87a07f7eddae @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae))
  :named kinding_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(32,29-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dcaed8350e33e652d51b87a07f7eddae @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dcaed8350e33e652d51b87a07f7eddae @x2 @x3)))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae))
  :named FStar.OrdSet_pre_typing_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae))
; interpretation_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(32,29-32,53)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dcaed8350e33e652d51b87a07f7eddae @x1 @x2))
     (and
      ;; def=FStar.OrdSet.fst(32,29-32,53); use=FStar.OrdSet.fst(32,29-32,53)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dcaed8350e33e652d51b87a07f7eddae @x1 @x2)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae))
  :named FStar.OrdSet_interpretation_Tm_arrow_dcaed8350e33e652d51b87a07f7eddae))
(declare-fun Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 (Term Term Term) Term)
; typing_Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(32,21-32,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 @x0 @x1 @x2)
     (Tm_arrow_dcaed8350e33e652d51b87a07f7eddae @x0 @x1))
    :pattern ((Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 @x0 @x1 @x2))
    :qid typing_Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4))
  :named typing_Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4))
; interpretation_Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(32,21-32,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 @x1 @x2 @x3) @x0)
     (Prims.l_imp (ApplyTT @x3 (Prims.__proj__Cons__item__tl U_zero @x1 @x0)) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4))
  :named interpretation_Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(32,21-32,78)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1)
       (Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 @x0 @x1 @x2)))
     ;; def=FStar.OrdSet.fst(32,21-32,78); use=FStar.OrdSet.fst(32,21-32,78)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1))
         ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(32,55-32,69)
         (Valid
          ;; def=FStar.OrdSet.fst(32,55-32,69); use=FStar.OrdSet.fst(32,55-32,69)
          (ApplyTT @x2 (Prims.__proj__Cons__item__tl U_zero @x0 @x3))))
        ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(32,74-32,77)
        (Valid
         ;; def=FStar.OrdSet.fst(32,74-32,77); use=FStar.OrdSet.fst(32,74-32,77)
         (ApplyTT @x2 @x3)))
       :qid l_quant_interp_05329c64ff7e76ad065a1c434db511e9.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x0 @x1)
        (Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 @x0 @x1 @x2))))
    :qid l_quant_interp_05329c64ff7e76ad065a1c434db511e9))
  :named l_quant_interp_05329c64ff7e76ad065a1c434db511e9))
; Encoding query formula : forall (t: Prims.eqtype)
;   (f: FStar.OrdSet.cmp t)
;   (p: (_: FStar.OrdSet.ordset t f -> Prims.prop))
;   (x: FStar.OrdSet.ordset t f)
;   (t: Prims.eqtype)
;   (f: FStar.OrdSet.cmp t)
;   (p: (_: FStar.OrdSet.ordset t f -> Prims.prop))
;   (x: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length x << FStar.List.Tot.Base.length x}).
;   ((forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) ==>
;     (forall (l: FStar.OrdSet.ordset t f {Cons? l}).
;         (FStar.OrdSet.sorted f l /\ Cons? l ==> Cons? l) /\
;         (forall (any_result: l: FStar.OrdSet.ordset t f {Cons? l}).
;             l == any_result ==>
;             (forall (any_result: Prims.list t). l.tl == any_result ==> FStar.OrdSet.sorted f l.tl)))
;   ) /\
;   (forall (any_result: Prims.prop).
;       (forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) /\
;       (forall (l: FStar.OrdSet.ordset t f {Cons? l}). p l.tl ==> p l) ==
;       any_result ==>
;       (forall (l: FStar.OrdSet.ordset t f {FStar.List.Tot.Base.length l < 2}). p l) ==>
;       (forall (l: FStar.OrdSet.ordset t f {Cons? l}).
;           (FStar.OrdSet.sorted f l /\ Cons? l ==> Cons? l) /\
;           (forall (any_result: l: FStar.OrdSet.ordset t f {Cons? l}).
;               l == any_result ==>
;               (forall (any_result: Prims.list t). l.tl == any_result ==> FStar.OrdSet.sorted f l.tl)
;           )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec base_induction’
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
   ;; def=FStar.OrdSet.fst(30,0-38,42); use=FStar.OrdSet.fst(30,0-38,42)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x0 @x1))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x4 Prims.eqtype)
       (HasType @x5 (FStar.OrdSet.cmp @x4))
       (HasType @x6 (Tm_arrow_9d2dc68f089e599ad69ce3152d5af924 @x4 @x5))
       (HasType @x7 (Tm_refine_6fc8ef6b8b4afef88fe6b3ec4aab83bb @x4 @x0 @x3 @x5)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(30,24-38,42)
      (and
       (implies
        ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(31,20-31,77)
        (forall ((@x8 Term))
         (! (implies
           (HasType @x8 (Tm_refine_f1a55423107c76745f63d330794be43d @x4 @x5))
           ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(31,73-31,76)
           (Valid
            ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(31,73-31,76)
            (ApplyTT @x6 @x8)))
          :qid @query.1))
        ;; def=FStar.OrdSet.fst(31,20-32,78); use=FStar.OrdSet.fst(31,20-32,78)
        (forall ((@x8 Term))
         (! (implies
           (HasType @x8 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x4 @x5))
           ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(32,55-32,77)
           (and
            (implies
             ;; def=FStar.OrdSet.fst(19,29-32,51); use=FStar.OrdSet.fst(32,67-32,68)
             (and
              ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(32,67-32,68)
              (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x8))
              ;; def=FStar.OrdSet.fst(32,44-32,51); use=FStar.OrdSet.fst(32,67-32,68)
              (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x4 @x8)))
             ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(32,67-32,68)
             (or
              label_1
              ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(32,67-32,68)
              (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x4 @x8))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(32,55-32,77)
            (forall ((@x9 Term))
             (! (implies
               (and
                (HasType @x9 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x4 @x5))
                ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(32,55-32,77)
                (= @x8 @x9))
               ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(32,55-32,77)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType @x10 (Prims.list U_zero @x4))
                   ;; def=FStar.OrdSet.fst(30,33-32,69); use=FStar.OrdSet.fst(32,55-32,69)
                   (= (Prims.__proj__Cons__item__tl U_zero @x4 @x8) @x10))
                  ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(32,57-32,69)
                  (or
                   label_2
                   ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(32,57-32,69)
                   (BoxBool_proj_0
                    (FStar.OrdSet.sorted @x4 @x5 (Prims.__proj__Cons__item__tl U_zero @x4 @x8)))))
                 :qid @query.4)))
              :qid @query.3))))
          :qid @query.2)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(30,24-38,42)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.OrdSet.fst(30,24-38,42)
           (=
            (Prims.l_and
             (Prims.l_Forall
              U_zero
              (Tm_refine_f1a55423107c76745f63d330794be43d @x4 @x5)
              (Tm_abs_47af65137cdf3b7ab48958fc91875ea1 @x4 @x5 @x6))
             (Prims.l_Forall
              U_zero
              (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x4 @x5)
              (Tm_abs_b18f8a1d8c73def3c7ba3338dd251ac4 @x4 @x5 @x6)))
            @x8)
           ;; def=FStar.OrdSet.fst(31,20-31,77); use=FStar.OrdSet.fst(33,19-33,22)
           (forall ((@x9 Term))
            (! (implies
              (HasType @x9 (Tm_refine_f1a55423107c76745f63d330794be43d @x4 @x5))
              ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(33,19-33,22)
              (Valid
               ;; def=FStar.OrdSet.fst(31,73-31,76); use=FStar.OrdSet.fst(33,19-33,22)
               (ApplyTT @x6 @x9)))
             :qid @query.6)))
          ;; def=FStar.OrdSet.fst(31,4-31,9); use=FStar.OrdSet.fst(33,19-33,22)
          (forall ((@x9 Term))
           (! (implies
             (HasType @x9 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x4 @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(33,19-33,22)
             (and
              (implies
               ;; def=FStar.OrdSet.fst(19,29-32,51); use=FStar.OrdSet.fst(33,19-33,22)
               (and
                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(33,19-33,22)
                (BoxBool_proj_0 (FStar.OrdSet.sorted @x4 @x5 @x9))
                ;; def=FStar.OrdSet.fst(32,44-32,51); use=FStar.OrdSet.fst(33,19-33,22)
                (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x4 @x9)))
               ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(32,67-32,68)
               (or
                label_3
                ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(33,19-33,22)
                (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x4 @x9))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(33,19-33,22)
              (forall ((@x10 Term))
               (! (implies
                 (and
                  (HasType @x10 (Tm_refine_e481ca8d8b9973f513aef71e0d3bbcb9 @x4 @x5))
                  ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(33,19-33,22)
                  (= @x9 @x10))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(33,19-33,22)
                 (forall ((@x11 Term))
                  (! (implies
                    (and
                     (HasType @x11 (Prims.list U_zero @x4))
                     ;; def=FStar.OrdSet.fst(30,33-32,69); use=FStar.OrdSet.fst(33,19-33,22)
                     (= (Prims.__proj__Cons__item__tl U_zero @x4 @x9) @x11))
                    ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(31,4-31,9)
                    (or
                     label_4
                     ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(33,19-33,22)
                     (BoxBool_proj_0
                      (FStar.OrdSet.sorted @x4 @x5 (Prims.__proj__Cons__item__tl U_zero @x4 @x9)))))
                   :qid @query.9)))
                :qid @query.8))))
            :qid @query.7)))
         :qid @query.5))))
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

; QUERY ID: (FStar.OrdSet.base_induction, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.eqtype) (_: FStar.OrdSet.cmp _).
;   (* - Could not prove post-condition *) FStar.OrdSet.sorted _ []
; Context: While encoding a query
; While typechecking the top-level declaration ‘let empty’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(40,18-40,20)
      (or
       label_1
       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(40,18-40,20)
       (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 (Prims.Nil U_zero @x0)))))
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

; QUERY ID: (FStar.OrdSet.empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdSet.tail’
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
   ;; def=FStar.OrdSet.fsti(39,0-39,69); use=FStar.OrdSet.fsti(39,0-39,69)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fsti(39,13-39,69); use=FStar.OrdSet.fsti(39,13-39,69)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(39,46-39,47)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(39,46-39,47)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(39,46-39,47)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.tail, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.empty (Term Term) Term)
; Equation for FStar.OrdSet.empty
;;; Fact-ids: Name FStar.OrdSet.empty; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(40,4-40,9); use=FStar.OrdSet.fst(40,4-40,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.OrdSet.empty @x0 @x1) (Prims.Nil U_zero @x0))
    :pattern ((FStar.OrdSet.empty @x0 @x1))
    :qid equation_FStar.OrdSet.empty))
  :named equation_FStar.OrdSet.empty))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.empty; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(40,4-40,9); use=FStar.OrdSet.fst(40,4-40,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     (HasType (FStar.OrdSet.empty @x0 @x1) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.empty @x0 @x1))
    :qid typing_FStar.OrdSet.empty))
  :named typing_FStar.OrdSet.empty))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named refinement_kinding_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(42,4-42,8)
      (not (= @x1 (FStar.OrdSet.empty @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named refinement_interpretation_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
; haseq for Tm_refine_9e27868bf8b51c15d65a2cfa9537b200
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))))
    :qid haseqTm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named haseqTm_refine_9e27868bf8b51c15d65a2cfa9537b200))

; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   (FStar.OrdSet.sorted f s /\ s <> FStar.OrdSet.empty ==> Cons? s) /\
;   (forall (any_result: s: FStar.OrdSet.ordset a f {s <> FStar.OrdSet.empty}).
;       s == any_result ==>
;       (forall (any_result: Prims.list a). s.tl == any_result ==> FStar.OrdSet.sorted f s.tl))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tail’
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
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(42,19-42,29)
      (and
       (implies
        ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(42,28-42,29)
        (and
         ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(42,28-42,29)
         (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x2))
         ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(42,28-42,29)
         (not (= @x2 (FStar.OrdSet.empty @x0 @x1))))
        ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(42,28-42,29)
        (or
         label_1
         ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(42,28-42,29)
         (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x2))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(42,19-42,29)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))
           ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(42,19-42,29)
           (= @x2 @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(42,19-42,29)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Prims.list U_zero @x0))
              ;; def=FStar.OrdSet.fst(42,19-42,43); use=FStar.OrdSet.fst(42,19-42,29)
              (= (Prims.__proj__Cons__item__tl U_zero @x0 @x2) @x4))
             ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(42,19-42,29)
             (or
              label_2
              ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(42,19-42,29)
              (BoxBool_proj_0
               (FStar.OrdSet.sorted @x0 @x1 (Prims.__proj__Cons__item__tl U_zero @x0 @x2)))))
            :qid @query.2)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.tail, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let tail’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(42,19-42,29); use=FStar.OrdSet.fst(42,19-42,29)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(42,4-42,8)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(42,19-42,29)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(42,19-42,29)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.tail, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (f: FStar.OrdSet.cmp a).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset a f).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdSet.head’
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
   ;; def=FStar.OrdSet.fsti(40,0-40,60); use=FStar.OrdSet.fsti(40,0-40,60)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fsti(40,13-40,60); use=FStar.OrdSet.fsti(40,13-40,60)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(40,46-40,47)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(40,46-40,47)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(40,46-40,47)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.head, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 (Term Term) Term)
; haseq for Tm_refine_9e27868bf8b51c15d65a2cfa9537b200
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))))
    :qid haseqTm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named haseqTm_refine_9e27868bf8b51c15d65a2cfa9537b200))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fsti(39,46-39,54); use=FStar.OrdSet.fst(42,4-42,8)
      (not (= @x1 (FStar.OrdSet.empty @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named refinement_interpretation_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.tail; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(39,32-39,56); use=FStar.OrdSet.fst(42,4-42,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
  :named refinement_kinding_Tm_refine_9e27868bf8b51c15d65a2cfa9537b200))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (_: Prims.eqtype)
;   (_: FStar.OrdSet.cmp _)
;   (s: FStar.OrdSet.ordset _ _ {s <> FStar.OrdSet.empty}).
;   (* - Could not prove post-condition *)
;   FStar.OrdSet.sorted _ s /\ s <> FStar.OrdSet.empty ==> Cons? s
; Context: While encoding a query
; While typechecking the top-level declaration ‘let head’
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
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (Tm_refine_9e27868bf8b51c15d65a2cfa9537b200 @x0 @x1))
       ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(43,28-43,29)
       (BoxBool_proj_0 (FStar.OrdSet.sorted @x0 @x1 @x2))
       ;; def=FStar.OrdSet.fsti(40,46-40,54); use=FStar.OrdSet.fst(43,28-43,29)
       (not (= @x2 (FStar.OrdSet.empty @x0 @x1))))
      ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(43,28-43,29)
      (or
       label_1
       ;; def=Prims.fst(578,4-578,8); use=FStar.OrdSet.fst(43,28-43,29)
       (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x0 @x2))))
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

; QUERY ID: (FStar.OrdSet.head, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.eqtype) (_: FStar.OrdSet.cmp _).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (s: FStar.OrdSet.ordset _ _).
;     (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;     Prims.hasEq (FStar.OrdSet.ordset _ _)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let head’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
      ;; def=FStar.OrdSet.fst(43,19-43,29); use=FStar.OrdSet.fst(43,19-43,29)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(43,4-43,8)
         (or
          label_1
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(43,19-43,29)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(43,19-43,29)
           (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.head, 3)
; STATUS: unsat
