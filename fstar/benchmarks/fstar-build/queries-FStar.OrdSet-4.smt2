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

(declare-fun FStar.OrdSet.cmp (Term) Term)
(declare-fun FStar.OrdSet.ordset (Term Term) Term)
(declare-fun FStar.OrdSet.sorted (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.sorted.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.total_order (Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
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
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_ab7002f28034b3367f374997a0b53d50 (Term) Term)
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
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(21,4-21,7); use=FStar.Set.fsti(21,4-21,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.Set.set @x0))
    :qid typing_FStar.Set.set))
  :named typing_FStar.Set.set))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp a (FStar.OrdSet.cmp a)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; s : FStar.OrdSet.ordset a f (FStar.OrdSet.ordset a f)
(declare-fun x_3963c708585e84be8cb36ae94c32dace_2 () Term)
; binder_x_3963c708585e84be8cb36ae94c32dace_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_3963c708585e84be8cb36ae94c32dace_2
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))
  :named binder_x_3963c708585e84be8cb36ae94c32dace_2))
(declare-fun Tm_refine_b25602abb12ed01b9862c1c773680ba1 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,16-751,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b25602abb12ed01b9862c1c773680ba1))
  :named refinement_kinding_Tm_refine_b25602abb12ed01b9862c1c773680ba1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,16-751,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,16-751,56)
      ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,16-751,56)
      (or
       ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(749,2-751,56)
       (Valid
        ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(749,2-751,56)
        (Prims.precedes
         (U_succ U_zero)
         (U_succ U_zero)
         Prims.eqtype
         Prims.eqtype
         @x2
         x_9cd1733a5204f989dbb2f01d5984df93_0))
       ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,16-751,56)
       (and
        ;; def=FStar.OrdSet.fst(748,16-748,17); use=FStar.OrdSet.fst(748,16-748,17)
        (Valid
         ;; def=FStar.OrdSet.fst(748,16-748,17); use=FStar.OrdSet.fst(748,16-748,17)
         (Prims.op_Equals_Equals_Equals
          (U_succ U_zero)
          Prims.eqtype
          Prims.eqtype
          @x2
          x_9cd1733a5204f989dbb2f01d5984df93_0))
        ;; def=FStar.OrdSet.fst(748,19-751,56); use=FStar.OrdSet.fst(748,19-751,56)
        (or
         ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(749,2-751,56)
         (Valid
          ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(749,2-751,56)
          (Prims.precedes
           U_zero
           U_zero
           (FStar.OrdSet.cmp @x2)
           (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x3
           x_8ef5587a6264fd81b0d3cac747e5a773_1))
         ;; def=FStar.OrdSet.fst(748,19-751,56); use=FStar.OrdSet.fst(748,19-751,56)
         (and
          ;; def=FStar.OrdSet.fst(748,19-748,20); use=FStar.OrdSet.fst(748,19-748,20)
          (Valid
           ;; def=FStar.OrdSet.fst(748,19-748,20); use=FStar.OrdSet.fst(748,19-748,20)
           (Prims.op_Equals_Equals_Equals
            U_zero
            (FStar.OrdSet.cmp @x2)
            (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
            @x3
            x_8ef5587a6264fd81b0d3cac747e5a773_1))
          ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(749,2-751,56)
          (Valid
           ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(749,2-751,56)
           (Prims.precedes
            U_zero
            U_zero
            (FStar.OrdSet.ordset @x2 @x3)
            (FStar.OrdSet.ordset
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1)
            @x1
            x_3963c708585e84be8cb36ae94c32dace_2))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_b25602abb12ed01b9862c1c773680ba1))
  :named refinement_interpretation_Tm_refine_b25602abb12ed01b9862c1c773680ba1))
; haseq for Tm_refine_b25602abb12ed01b9862c1c773680ba1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,16-751,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x0 @x1))))
    :qid haseqTm_refine_b25602abb12ed01b9862c1c773680ba1))
  :named haseqTm_refine_b25602abb12ed01b9862c1c773680ba1))
(declare-fun FStar.OrdSet.as_set (Term Term Term) Term)

; _: _: ordset a f {a << a \/ a === a /\ (f << f \/ f === f /\ _ << s)} -> S.set a
(declare-fun Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d () Term)
; kinding_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,8-751,56)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
  :named FStar.OrdSet_pre_typing_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
; interpretation_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,8-751,56)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d)
     (and
      ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,8-751,56)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 (FStar.OrdSet.cmp @x1))
          (HasType @x3 (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) (FStar.Set.set @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,8-751,56)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.OrdSet_interpretation_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d.2))
      ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(748,8-751,56)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 (FStar.OrdSet.cmp @x1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.OrdSet_interpretation_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
    :qid FStar.OrdSet_interpretation_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
  :named FStar.OrdSet_interpretation_Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
(declare-fun FStar.OrdSet.as_set@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.as_set@tok @x0) @x1) @x2)
     (FStar.OrdSet.as_set @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.as_set@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.OrdSet.as_set))
  :named token_correspondence_FStar.OrdSet.as_set))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.OrdSet.as_set@tok Tm_arrow_0b0f2eaf2710b391d236b122e39a0c0d))
     ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.OrdSet.as_set@tok @x1) @x2) @x3)
        (FStar.OrdSet.as_set @x1 @x2 @x3))
       :pattern ((FStar.OrdSet.as_set @x1 @x2 @x3))
       :qid function_token_typing_FStar.OrdSet.as_set.1)))
    :pattern ((ApplyTT @x0 FStar.OrdSet.as_set@tok))
    :qid function_token_typing_FStar.OrdSet.as_set))
  :named function_token_typing_FStar.OrdSet.as_set))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (Tm_refine_b25602abb12ed01b9862c1c773680ba1 @x0 @x1)))
     (HasType (FStar.OrdSet.as_set @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.OrdSet.as_set @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.as_set))
  :named typing_FStar.OrdSet.as_set))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Set.set a)).
;   (forall (x: FStar.Set.set a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? s) /\ ~(Cons? s) ==> Prims.l_False) /\
;   (~(Nil? s) ==>
;     (forall (b: a) (b: Prims.list a).
;         s == b :: b ==> FStar.OrdSet.sorted f b /\ (a << a \/ (f << f \/ b << s))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec as_set’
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
       (HasType @x0 (Prims.pure_post U_zero (FStar.Set.set x_9cd1733a5204f989dbb2f01d5984df93_0)))
       ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSet.fst(749,2-751,56)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(749,2-751,56)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(749,2-751,56)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(749,2-751,56)
      (and
       (implies
        ;; def=FStar.OrdSet.fst(748,21-748,22); use=FStar.OrdSet.fst(749,8-749,9)
        (and
         ;; def=FStar.OrdSet.fst(748,21-748,22); use=FStar.OrdSet.fst(749,8-749,9)
         (not
          ;; def=FStar.OrdSet.fst(748,21-748,22); use=FStar.OrdSet.fst(749,8-749,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_3963c708585e84be8cb36ae94c32dace_2)))
         ;; def=FStar.OrdSet.fst(748,21-748,22); use=FStar.OrdSet.fst(749,8-749,9)
         (not
          ;; def=FStar.OrdSet.fst(748,21-748,22); use=FStar.OrdSet.fst(749,8-749,9)
          (BoxBool_proj_0
           (Prims.uu___is_Cons
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_3963c708585e84be8cb36ae94c32dace_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(749,2-751,56)
        (not
         ;; def=FStar.OrdSet.fst(748,21-748,22); use=FStar.OrdSet.fst(749,8-749,9)
         (BoxBool_proj_0
          (Prims.uu___is_Nil
           U_zero
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_3963c708585e84be8cb36ae94c32dace_2)))
        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(749,2-751,56)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
           ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(749,2-751,56)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
               ;; def=FStar.OrdSet.fst(748,21-751,10); use=FStar.OrdSet.fst(749,8-751,10)
               (=
                x_3963c708585e84be8cb36ae94c32dace_2
                (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x2)))
              ;; def=FStar.OrdSet.fst(19,29-751,56); use=FStar.OrdSet.fst(751,53-751,55)
              (and
               ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(751,53-751,55)
               (or
                label_2
                ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(751,53-751,55)
                (BoxBool_proj_0
                 (FStar.OrdSet.sorted
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  @x2)))
               ;; def=FStar.OrdSet.fst(748,16-751,56); use=FStar.OrdSet.fst(751,53-751,55)
               (or
                label_3
                ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(751,53-751,55)
                (Valid
                 ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(751,53-751,55)
                 (Prims.precedes
                  (U_succ U_zero)
                  (U_succ U_zero)
                  Prims.eqtype
                  Prims.eqtype
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(751,53-751,55)
                (Valid
                 ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(751,53-751,55)
                 (Prims.precedes
                  U_zero
                  U_zero
                  (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                  (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  x_8ef5587a6264fd81b0d3cac747e5a773_1))
                ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(751,53-751,55)
                (Valid
                 ;; def=FStar.OrdSet.fst(749,2-751,56); use=FStar.OrdSet.fst(751,53-751,55)
                 (Prims.precedes
                  U_zero
                  U_zero
                  (FStar.OrdSet.ordset
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_8ef5587a6264fd81b0d3cac747e5a773_1)
                  (FStar.OrdSet.ordset
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_8ef5587a6264fd81b0d3cac747e5a773_1)
                  @x2
                  x_3963c708585e84be8cb36ae94c32dace_2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.as_set, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.mem (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.mem.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.as_set (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.as_set.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.OrdSet.mem (Term Term Term Term) Term)
(declare-fun FStar.Set.empty (Term) Term)
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun FStar.Set.singleton (Term Term) Term)
(declare-fun FStar.Set.union (Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.as_set; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.OrdSet.as_set @x0 @x1 @x2)
     (FStar.OrdSet.as_set.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.OrdSet.as_set @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.OrdSet.as_set.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.as_set.fuel_instrumented))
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
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.as_set; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.as_set.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.OrdSet.as_set.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.as_set.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.OrdSet.as_set.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.as_set.fuel_instrumented))
; Equation for FStar.OrdSet.mem
;;; Fact-ids: Name FStar.OrdSet.mem; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(45,4-45,7); use=FStar.OrdSet.fst(45,4-45,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.OrdSet.mem @x0 @x1 @x2 @x3) (FStar.List.Tot.Base.mem @x0 @x2 @x3))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x2 @x3))
    :qid equation_FStar.OrdSet.mem))
  :named equation_FStar.OrdSet.mem))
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
; Equation for fuel-instrumented recursive function: FStar.OrdSet.as_set
;;; Fact-ids: Name FStar.OrdSet.as_set; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x1 @x2)))
     (=
      (FStar.OrdSet.as_set.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (FStar.Set.empty @x1)
        (ite
         (is-Prims.Cons @lb4)
         (FStar.Set.union
          @x1
          (FStar.Set.singleton @x1 (Prims.Cons_@hd @lb4))
          (FStar.OrdSet.as_set.fuel_instrumented @u0 @x1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.OrdSet.as_set.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.OrdSet.as_set.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.as_set.fuel_instrumented))
; Lemma: FStar.Set.mem_empty
;;; Fact-ids: Name FStar.Set.mem_empty; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (not (BoxBool_proj_0 (FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.empty @x0)))
    :qid lemma_FStar.Set.mem_empty))
  :named lemma_FStar.Set.mem_empty))
; Lemma: FStar.Set.mem_singleton
;;; Fact-ids: Name FStar.Set.mem_singleton; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     ;; def=FStar.Set.fsti(66,12-66,41); use=FStar.Set.fsti(66,12-66,41)
     (= (FStar.Set.mem @x0 @x2 (FStar.Set.singleton @x0 @x1)) (Prims.op_Equality @x0 @x1 @x2)))
    :pattern ((FStar.Set.mem @x0 @x2 (FStar.Set.singleton @x0 @x1)))
    :qid lemma_FStar.Set.mem_singleton))
  :named lemma_FStar.Set.mem_singleton))
; Lemma: FStar.Set.mem_union
;;; Fact-ids: Name FStar.Set.mem_union; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (FStar.Set.set @x0))
      (HasType @x3 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(71,12-71,58); use=FStar.Set.fsti(71,12-71,58)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.union @x0 @x2 @x3))
      (Prims.op_BarBar (FStar.Set.mem @x0 @x1 @x2) (FStar.Set.mem @x0 @x1 @x3))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.union @x0 @x2 @x3)))
    :qid lemma_FStar.Set.mem_union))
  :named lemma_FStar.Set.mem_union))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.as_set; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x1 @x2)))
     (HasType (FStar.OrdSet.as_set.fuel_instrumented @u0 @x1 @x2 @x3) (FStar.Set.set @x1)))
    :pattern ((FStar.OrdSet.as_set.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.OrdSet.as_set.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.as_set.fuel_instrumented))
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
;;; Fact-ids: Name FStar.OrdSet.as_set; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(748,8-748,14); use=FStar.OrdSet.fst(748,8-748,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.as_set @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.OrdSet.as_set @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.as_set))
  :named typing_FStar.OrdSet.as_set))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.mem; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(45,4-45,7); use=FStar.OrdSet.fst(45,4-45,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.mem @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.mem))
  :named typing_FStar.OrdSet.mem))
; free var typing
;;; Fact-ids: Name FStar.Set.empty; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(33,4-33,9); use=FStar.Set.fsti(33,4-33,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.empty @x0) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.empty @x0))
    :qid typing_FStar.Set.empty))
  :named typing_FStar.Set.empty))
; free var typing
;;; Fact-ids: Name FStar.Set.mem; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(29,4-29,7); use=FStar.Set.fsti(29,4-29,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Set.mem @x0 @x1 @x2))
    :qid typing_FStar.Set.mem))
  :named typing_FStar.Set.mem))
; free var typing
;;; Fact-ids: Name FStar.Set.singleton; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(36,4-36,13); use=FStar.Set.fsti(36,4-36,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
     (HasType (FStar.Set.singleton @x0 @x1) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.singleton @x0 @x1))
    :qid typing_FStar.Set.singleton))
  :named typing_FStar.Set.singleton))
; free var typing
;;; Fact-ids: Name FStar.Set.union; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(39,4-39,9); use=FStar.Set.fsti(39,4-39,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.union @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.union @x0 @x1 @x2))
    :qid typing_FStar.Set.union))
  :named typing_FStar.Set.union))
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
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.OrdSet.cmp a (FStar.OrdSet.cmp a)
(declare-fun x_8ef5587a6264fd81b0d3cac747e5a773_1 () Term)
; binder_x_8ef5587a6264fd81b0d3cac747e5a773_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_8ef5587a6264fd81b0d3cac747e5a773_1
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_8ef5587a6264fd81b0d3cac747e5a773_1))
; s : FStar.OrdSet.ordset a f (FStar.OrdSet.ordset a f)
(declare-fun x_3963c708585e84be8cb36ae94c32dace_2 () Term)
; binder_x_3963c708585e84be8cb36ae94c32dace_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_3963c708585e84be8cb36ae94c32dace_2
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))
  :named binder_x_3963c708585e84be8cb36ae94c32dace_2))
; x : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_3 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_3
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_3 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.OrdSet.lemma_as_set_mem (Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.OrdSet.lemma_as_set_mem@tok () Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (FStar.OrdSet.mem x s <==> FStar.Set.mem x (FStar.OrdSet.as_set s)) ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? s) /\ ~(Cons? s) ==> Prims.l_False) /\
;       (s == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? s) ==>
;         (forall (b: a) (b: Prims.list a).
;             s == b :: b ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                 (x = b == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;                 (~(x = b = true) ==>
;                   (forall (b: Prims.bool).
;                       x = b == b ==>
;                       FStar.OrdSet.sorted f b /\
;                       (forall (any_result: Prims.list a).
;                           b == any_result ==>
;                           (a << a \/ (f << f \/ (b << s \/ b === s /\ x << x))) /\
;                           (forall (any_result: a).
;                               x == any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   (FStar.OrdSet.mem x b <==> FStar.Set.mem x (FStar.OrdSet.as_set b)
;                                   ) ==>
;                                   k pure_result)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec lemma_as_set_mem’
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
   ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(754,4-759,40)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(754,4-759,40)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.OrdSet.fsti(346,10-346,43); use=FStar.OrdSet.fst(754,4-759,40)
           (or
            label_2
            ;; def=FStar.OrdSet.fsti(346,10-346,43); use=FStar.OrdSet.fst(754,4-759,40)
            (iff
             ;; def=FStar.OrdSet.fsti(346,11-346,18); use=FStar.OrdSet.fst(754,4-759,40)
             (BoxBool_proj_0
              (FStar.OrdSet.mem
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_8ef5587a6264fd81b0d3cac747e5a773_1
               x_157b99e815dc43d99415725267e9c452_3
               x_3963c708585e84be8cb36ae94c32dace_2))
             ;; def=FStar.OrdSet.fsti(346,24-346,42); use=FStar.OrdSet.fst(754,4-759,40)
             (BoxBool_proj_0
              (FStar.Set.mem
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_157b99e815dc43d99415725267e9c452_3
               (FStar.OrdSet.as_set
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_8ef5587a6264fd81b0d3cac747e5a773_1
                x_3963c708585e84be8cb36ae94c32dace_2))))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(754,4-759,40)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(754,4-759,40)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(754,4-759,40)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(754,4-759,40)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(754,4-759,40)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(754,4-759,40)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(754,4-759,40)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(754,4-759,40)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(754,4-759,40)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(754,4-759,40)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(754,4-759,40)
         (and
          (implies
           ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(754,10-754,11)
           (and
            ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(754,10-754,11)
            (not
             ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(754,10-754,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_3963c708585e84be8cb36ae94c32dace_2)))
            ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(754,10-754,11)
            (not
             ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(754,10-754,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_3963c708585e84be8cb36ae94c32dace_2))))
           label_3)
          (implies
           ;; def=FStar.OrdSet.fst(753,31-755,8); use=FStar.OrdSet.fst(754,10-755,8)
           (=
            x_3963c708585e84be8cb36ae94c32dace_2
            (Prims.Nil U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(754,4-759,40)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(754,4-759,40)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(754,4-759,40)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(754,4-759,40)
           (not
            ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(754,10-754,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_3963c708585e84be8cb36ae94c32dace_2)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(754,4-759,40)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
              ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(754,4-759,40)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                  ;; def=FStar.OrdSet.fst(753,31-756,12); use=FStar.OrdSet.fst(754,10-756,12)
                  (=
                   x_3963c708585e84be8cb36ae94c32dace_2
                   (Prims.Cons U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x2 @x3)))
                 ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(754,4-759,40)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSet.fst(754,4-759,40)
                     (forall ((@x5 Term))
                      (! (implies
                        ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(754,4-759,40)
                        (Valid
                         ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSet.fst(754,4-759,40)
                         (ApplyTT @x1 @x5))
                        ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(754,4-759,40)
                        (Valid
                         ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSet.fst(754,4-759,40)
                         (ApplyTT @x4 @x5)))
                       :weight 0
                       :pattern ((ApplyTT @x4 @x5))
                       :qid @query.8)))
                    ;; def=Prims.fst(355,2-355,39); use=FStar.OrdSet.fst(754,4-759,40)
                    (and
                     (implies
                      ;; def=FStar.OrdSet.fst(757,11-757,17); use=FStar.OrdSet.fst(757,11-757,17)
                      (=
                       (Prims.op_Equality
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_157b99e815dc43d99415725267e9c452_3
                        @x2)
                       (BoxBool true))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(754,4-759,40)
                      (forall ((@x5 Term))
                       (! (implies
                         (HasType @x5 Prims.unit)
                         ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(754,4-759,40)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(754,4-759,40)
                          (ApplyTT @x4 @x5)))
                        :qid @query.9)))
                     (implies
                      ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSet.fst(754,4-759,40)
                      (not
                       ;; def=FStar.OrdSet.fst(757,11-757,17); use=FStar.OrdSet.fst(757,11-757,17)
                       (=
                        (Prims.op_Equality
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_157b99e815dc43d99415725267e9c452_3
                         @x2)
                        (BoxBool true)))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSet.fst(754,4-759,40)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.bool)
                          ;; def=FStar.OrdSet.fst(757,11-759,40); use=FStar.OrdSet.fst(757,11-759,40)
                          (=
                           (Prims.op_Equality
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_157b99e815dc43d99415725267e9c452_3
                            @x2)
                           @x5))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(754,4-759,40)
                         (and
                          ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(759,36-759,38)
                          (or
                           label_4
                           ;; def=FStar.OrdSet.fst(19,29-19,39); use=FStar.OrdSet.fst(759,36-759,38)
                           (BoxBool_proj_0
                            (FStar.OrdSet.sorted
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_8ef5587a6264fd81b0d3cac747e5a773_1
                             @x3)))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(754,4-759,40)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 (Prims.list U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                              ;; def=FStar.OrdSet.fsti(345,45-345,46); use=FStar.OrdSet.fst(754,4-759,40)
                              (= @x3 @x6))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(754,4-759,40)
                             (and
                              ;; def=FStar.OrdSet.fst(753,26-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                              (or
                               label_5
                               ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                               (Valid
                                ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                                (Prims.precedes
                                 (U_succ U_zero)
                                 (U_succ U_zero)
                                 Prims.eqtype
                                 Prims.eqtype
                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                 x_9cd1733a5204f989dbb2f01d5984df93_0))
                               ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                               (Valid
                                ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                                 (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_0)
                                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                                 x_8ef5587a6264fd81b0d3cac747e5a773_1))
                               ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                               (Valid
                                ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 (FStar.OrdSet.ordset
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1)
                                 (FStar.OrdSet.ordset
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1)
                                 @x3
                                 x_3963c708585e84be8cb36ae94c32dace_2))
                               ;; def=FStar.OrdSet.fst(753,31-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                               (and
                                ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(759,39-759,40)
                                (Valid
                                 ;; def=FStar.OrdSet.fst(753,31-753,32); use=FStar.OrdSet.fst(759,39-759,40)
                                 (Prims.op_Equals_Equals_Equals
                                  U_zero
                                  (FStar.OrdSet.ordset
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1)
                                  (FStar.OrdSet.ordset
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_8ef5587a6264fd81b0d3cac747e5a773_1)
                                  @x3
                                  x_3963c708585e84be8cb36ae94c32dace_2))
                                ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                                (Valid
                                 ;; def=FStar.OrdSet.fst(754,4-759,40); use=FStar.OrdSet.fst(759,39-759,40)
                                 (Prims.precedes
                                  U_zero
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_157b99e815dc43d99415725267e9c452_3
                                  x_157b99e815dc43d99415725267e9c452_3))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(754,4-759,40)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  ;; def=FStar.OrdSet.fsti(345,60-345,61); use=FStar.OrdSet.fst(754,4-759,40)
                                  (= x_157b99e815dc43d99415725267e9c452_3 @x7))
                                 ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(759,13-759,29)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=FStar.OrdSet.fsti(346,10-346,43); use=FStar.OrdSet.fst(759,13-759,29)
                                     (iff
                                      ;; def=FStar.OrdSet.fsti(346,11-346,18); use=FStar.OrdSet.fst(759,13-759,29)
                                      (BoxBool_proj_0
                                       (FStar.OrdSet.mem
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_8ef5587a6264fd81b0d3cac747e5a773_1
                                        x_157b99e815dc43d99415725267e9c452_3
                                        @x3))
                                      ;; def=FStar.OrdSet.fsti(346,24-346,42); use=FStar.OrdSet.fst(759,13-759,29)
                                      (BoxBool_proj_0
                                       (FStar.Set.mem
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_157b99e815dc43d99415725267e9c452_3
                                        (FStar.OrdSet.as_set
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_8ef5587a6264fd81b0d3cac747e5a773_1
                                         @x3)))))
                                    ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(759,13-759,29)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(759,13-759,29)
                                     (ApplyTT @x4 @x8)))
                                   :qid @query.13)))
                                :qid @query.12))))
                            :qid @query.11))))
                        :qid @query.10)))))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5)))))
        :qid @query.2)))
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

; QUERY ID: (FStar.OrdSet.lemma_as_set_mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.OrdSet.empty (Term Term) Term)
(declare-fun FStar.OrdSet.intersect (Term Term Term Term) Term)
(declare-fun FStar.OrdSet.remove_until_greater_than (Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.OrdSet.remove_until_greater_than.fuel_instrumented
 (Fuel Term Term Term Term)
 Term)
(declare-fun FStar.OrdSet.size_ (Term Term Term) Term)
(declare-fun FStar.OrdSet.smart_intersect (Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.smart_intersect.fuel_instrumented (Fuel Term Term Term Term) Term)
(declare-fun FStar.OrdSet.subset_ (Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.OrdSet.subset_.fuel_instrumented (Fuel Term Term Term Term) Term)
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Set.disjoint (Term Term Term) Term)
(declare-fun FStar.Set.equal (Term Term Term) Term)
(declare-fun FStar.Set.intersect (Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 (Term Term Term) Term)
(declare-fun Tm_refine_9930e659f44418723e7e63cf975db57b (Term Term Term Term) Term)
(declare-fun Tm_refine_9f91219a7ace45b86e296af0e88aa224 (Term Term Term Term) Term)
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
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(167,8-167,33); use=FStar.OrdSet.fst(167,8-167,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.remove_until_greater_than @x0 @x1 @x2 @x3)
     (FStar.OrdSet.remove_until_greater_than.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.remove_until_greater_than @x0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,8-220,23); use=FStar.OrdSet.fst(220,8-220,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.smart_intersect @x0 @x1 @x2 @x3)
     (FStar.OrdSet.smart_intersect.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.smart_intersect @x0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.OrdSet.smart_intersect.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.smart_intersect.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSet.subset'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(149,8-149,15); use=FStar.OrdSet.fst(149,8-149,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.subset_ @x0 @x1 @x2 @x3)
     (FStar.OrdSet.subset_.fuel_instrumented MaxFuel @x0 @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.subset_ @x0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.OrdSet.subset_.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSet.subset_.fuel_instrumented))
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
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(167,8-167,33); use=FStar.OrdSet.fst(167,8-167,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdSet.remove_until_greater_than.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
     (FStar.OrdSet.remove_until_greater_than.fuel_instrumented ZFuel @x1 @x2 @x3 @x4))
    :pattern
     ((FStar.OrdSet.remove_until_greater_than.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,8-220,23); use=FStar.OrdSet.fst(220,8-220,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdSet.smart_intersect.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
     (FStar.OrdSet.smart_intersect.fuel_instrumented ZFuel @x1 @x2 @x3 @x4))
    :pattern ((FStar.OrdSet.smart_intersect.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.OrdSet.smart_intersect.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.smart_intersect.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSet.subset'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(149,8-149,15); use=FStar.OrdSet.fst(149,8-149,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdSet.subset_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
     (FStar.OrdSet.subset_.fuel_instrumented ZFuel @x1 @x2 @x3 @x4))
    :pattern ((FStar.OrdSet.subset_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.OrdSet.subset_.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSet.subset_.fuel_instrumented))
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
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Equation for FStar.OrdSet.empty
;;; Fact-ids: Name FStar.OrdSet.empty; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(40,4-40,9); use=FStar.OrdSet.fst(40,4-40,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.OrdSet.empty @x0 @x1) (Prims.Nil U_zero @x0))
    :pattern ((FStar.OrdSet.empty @x0 @x1))
    :qid equation_FStar.OrdSet.empty))
  :named equation_FStar.OrdSet.empty))
; Equation for FStar.OrdSet.intersect
;;; Fact-ids: Name FStar.OrdSet.intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(248,4-248,13); use=FStar.OrdSet.fst(248,4-248,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.smart_intersect @x0 @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.intersect @x0 @x1 @x2 @x3))
    :qid equation_FStar.OrdSet.intersect))
  :named equation_FStar.OrdSet.intersect))
; Equation for FStar.OrdSet.size'
;;; Fact-ids: Name FStar.OrdSet.size'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(139,4-139,9); use=FStar.OrdSet.fst(139,4-139,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.OrdSet.size_ @x0 @x1 @x2) (FStar.List.Tot.Base.length U_zero @x0 @x2))
    :pattern ((FStar.OrdSet.size_ @x0 @x1 @x2))
    :qid equation_FStar.OrdSet.size_))
  :named equation_FStar.OrdSet.size_))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
; Equation for FStar.Set.disjoint
;;; Fact-ids: Name FStar.Set.disjoint; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(46,4-46,12); use=FStar.Set.fsti(46,4-46,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Set.disjoint @x0 @x1 @x2)
     (FStar.Set.equal @x0 (FStar.Set.intersect @x0 @x1 @x2) (FStar.Set.empty @x0)))
    :pattern ((FStar.Set.disjoint @x0 @x1 @x2))
    :qid equation_FStar.Set.disjoint))
  :named equation_FStar.Set.disjoint))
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
; Equation for fuel-instrumented recursive function: FStar.OrdSet.remove_until_greater_than
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(167,8-167,33); use=FStar.OrdSet.fst(167,8-167,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (=
      (FStar.OrdSet.remove_until_greater_than.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        (FStar.Pervasives.Native.Mktuple2
         U_zero
         U_zero
         (FStar.OrdSet.ordset @x1 @x2)
         Prims.bool
         (Prims.Nil U_zero @x1)
         (BoxBool false))
        (ite
         (is-Prims.Cons @lb5)
         (let ((@lb6 (Prims.op_Equality @x1 (Prims.Cons_@hd @lb5) @x3)))
          (ite
           (= @lb6 (BoxBool true))
           (FStar.Pervasives.Native.Mktuple2
            U_zero
            U_zero
            (FStar.OrdSet.ordset @x1 @x2)
            Prims.bool
            (Prims.Cons_@tl @lb5)
            (BoxBool true))
           (let ((@lb7 (ApplyTT (ApplyTT @x2 @x3) (Prims.Cons_@hd @lb5))))
            (ite
             (= @lb7 (BoxBool true))
             (FStar.Pervasives.Native.Mktuple2
              U_zero
              U_zero
              (FStar.OrdSet.ordset @x1 @x2)
              Prims.bool
              @x4
              (BoxBool false))
             (FStar.OrdSet.remove_until_greater_than.fuel_instrumented
              @u0
              @x1
              @x2
              @x3
              (Prims.Cons_@tl @lb5))))))
         Tm_unit)))))
    :weight 0
    :pattern
     ((FStar.OrdSet.remove_until_greater_than.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.OrdSet.smart_intersect
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,8-220,23); use=FStar.OrdSet.fst(220,8-220,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (=
      (FStar.OrdSet.smart_intersect.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        (Prims.Nil U_zero @x1)
        (ite
         (is-Prims.Cons @lb5)
         (let ((@lb6 @x4))
          (ite
           (is-Prims.Nil @lb6)
           (Prims.Nil U_zero @x1)
           (ite
            (is-Prims.Cons @lb6)
            (let ((@lb7 (Prims.op_Equality @x1 (Prims.Cons_@hd @lb5) (Prims.Cons_@hd @lb6))))
             (ite
              (= @lb7 (BoxBool true))
              (Prims.Cons
               U_zero
               @x1
               (Prims.Cons_@hd @lb5)
               (FStar.OrdSet.smart_intersect.fuel_instrumented
                @u0
                @x1
                @x2
                (Prims.Cons_@tl @lb5)
                (Prims.Cons_@tl @lb6)))
              (let ((@lb8 (ApplyTT (ApplyTT @x2 (Prims.Cons_@hd @lb5)) (Prims.Cons_@hd @lb6))))
               (ite
                (= @lb8 (BoxBool true))
                (let
                  ((@lb9
                    (FStar.OrdSet.remove_until_greater_than
                     @x1
                     @x2
                     (Prims.Cons_@hd @lb6)
                     (Prims.Cons_@tl @lb5))))
                 (let ((@lb10 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9)))
                  (ite
                   (= @lb10 (BoxBool true))
                   (Prims.Cons
                    U_zero
                    @x1
                    (Prims.Cons_@hd @lb6)
                    (FStar.OrdSet.smart_intersect.fuel_instrumented
                     @u0
                     @x1
                     @x2
                     (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
                     (Prims.Cons_@tl @lb6)))
                   (FStar.OrdSet.smart_intersect.fuel_instrumented
                    @u0
                    @x1
                    @x2
                    (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
                    (Prims.Cons_@tl @lb6)))))
                (let
                  ((@lb9
                    (FStar.OrdSet.remove_until_greater_than
                     @x1
                     @x2
                     (Prims.Cons_@hd @lb5)
                     (Prims.Cons_@tl @lb6))))
                 (let ((@lb10 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9)))
                  (ite
                   (= @lb10 (BoxBool true))
                   (Prims.Cons
                    U_zero
                    @x1
                    (Prims.Cons_@hd @lb5)
                    (FStar.OrdSet.smart_intersect.fuel_instrumented
                     @u0
                     @x1
                     @x2
                     (Prims.Cons_@tl @lb5)
                     (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)))
                   (FStar.OrdSet.smart_intersect.fuel_instrumented
                    @u0
                    @x1
                    @x2
                    (Prims.Cons_@tl @lb5)
                    (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)))))))))
            Tm_unit)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.OrdSet.smart_intersect.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.OrdSet.smart_intersect.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.smart_intersect.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.OrdSet.subset'
;;; Fact-ids: Name FStar.OrdSet.subset'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(149,8-149,15); use=FStar.OrdSet.fst(149,8-149,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (=
      (FStar.OrdSet.subset_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4)
      (let
        ((@lb5
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           U_zero
           (Prims.list U_zero @x1)
           (Prims.list U_zero @x1)
           @x3
           @x4)))
       (ite
        (is-Prims.Nil (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
        (BoxBool true)
        (ite
         (and
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
          (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (let
           ((@lb6
             (Prims.op_AmpAmp
              (ApplyTT
               (ApplyTT @x2 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
               (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
              (Prims.op_Equality
               @x1
               (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
               (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))))
          (ite
           (= @lb6 (BoxBool true))
           (FStar.OrdSet.subset_.fuel_instrumented
            @u0
            @x1
            @x2
            (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
            (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
           (let
             ((@lb7
               (Prims.op_AmpAmp
                (ApplyTT
                 (ApplyTT @x2 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
                 (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
                (Prims.op_Negation
                 (Prims.op_Equality
                  @x1
                  (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
                  (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))))))
            (ite
             (= @lb7 (BoxBool true))
             (BoxBool false)
             (FStar.OrdSet.subset_.fuel_instrumented
              @u0
              @x1
              @x2
              @x3
              (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))))))
         (BoxBool false))))))
    :weight 0
    :pattern ((FStar.OrdSet.subset_.fuel_instrumented (SFuel @u0) @x1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.OrdSet.subset_.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSet.subset_.fuel_instrumented))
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
; haseq for Tm_refine_786ee5344b17c46dfc4caae20f45c0d4
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(222,12-222,35); use=FStar.OrdSet.fst(222,12-222,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero @x0)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x0 @x1 @x2))))
    :qid haseqTm_refine_786ee5344b17c46dfc4caae20f45c0d4))
  :named haseqTm_refine_786ee5344b17c46dfc4caae20f45c0d4))
; haseq for Tm_refine_9930e659f44418723e7e63cf975db57b
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(168,4-175,27); use=FStar.OrdSet.fst(168,4-175,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (Tm_refine_9930e659f44418723e7e63cf975db57b @x0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.OrdSet.ordset @x0 @x1) Prims.bool))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max U_zero U_zero)
        (Tm_refine_9930e659f44418723e7e63cf975db57b @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9930e659f44418723e7e63cf975db57b))
  :named haseqTm_refine_9930e659f44418723e7e63cf975db57b))
; haseq for Tm_refine_9f91219a7ace45b86e296af0e88aa224
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,56-224,4); use=FStar.OrdSet.fst(220,56-224,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9f91219a7ace45b86e296af0e88aa224))
  :named haseqTm_refine_9f91219a7ace45b86e296af0e88aa224))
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
; Lemma: FStar.OrdSet.lemma_as_set_mem
;;; Fact-ids: Name FStar.OrdSet.lemma_as_set_mem; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 @x0))
     ;; def=FStar.OrdSet.fsti(346,10-346,43); use=FStar.OrdSet.fst(753,8-753,24)
     (iff
      ;; def=FStar.OrdSet.fsti(346,11-346,18); use=FStar.OrdSet.fst(753,8-753,24)
      (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x1 @x3 @x2))
      ;; def=FStar.OrdSet.fsti(346,24-346,42); use=FStar.OrdSet.fst(753,8-753,24)
      (BoxBool_proj_0
       (FStar.Set.mem @x0 @x3 (FStar.OrdSet.as_set.fuel_instrumented ZFuel @x0 @x1 @x2)))))
    :pattern
     ((FStar.OrdSet.mem @x0 @x1 @x3 @x2)
      (FStar.Set.mem @x0 @x3 (FStar.OrdSet.as_set.fuel_instrumented ZFuel @x0 @x1 @x2)))
    :qid lemma_FStar.OrdSet.lemma_as_set_mem))
  :named lemma_FStar.OrdSet.lemma_as_set_mem))
; Lemma: FStar.OrdSet.lemma_intersect_symmetric
;;; Fact-ids: Name FStar.OrdSet.lemma_intersect_symmetric; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(320,35-320,71); use=FStar.OrdSet.fst(718,4-718,29)
     (= (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.intersect @x0 @x1 @x3 @x2)))
    :pattern ((FStar.OrdSet.intersect @x0 @x1 @x2 @x3))
    :pattern ((FStar.OrdSet.intersect @x0 @x1 @x3 @x2))
    :qid lemma_FStar.OrdSet.lemma_intersect_symmetric))
  :named lemma_FStar.OrdSet.lemma_intersect_symmetric))
; Lemma: FStar.OrdSet.mem_empty
;;; Fact-ids: Name FStar.OrdSet.mem_empty; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)) (HasType @x2 @x0))
     (not (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x1 @x2 (FStar.OrdSet.empty @x0 @x1)))))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x2 (FStar.OrdSet.empty @x0 @x1)))
    :qid lemma_FStar.OrdSet.mem_empty))
  :named lemma_FStar.OrdSet.mem_empty))
; Lemma: FStar.OrdSet.mem_intersect
;;; Fact-ids: Name FStar.OrdSet.mem_intersect; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x4 @x0))
     ;; def=FStar.OrdSet.fsti(117,37-118,73); use=FStar.OrdSet.fst(374,4-374,17)
     (=
      (FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.intersect @x0 @x1 @x2 @x3))
      (Prims.op_AmpAmp (FStar.OrdSet.mem @x0 @x1 @x4 @x2) (FStar.OrdSet.mem @x0 @x1 @x4 @x3))))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.intersect @x0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdSet.mem_intersect))
  :named lemma_FStar.OrdSet.mem_intersect))
; Lemma: FStar.Set.disjoint_not_in_both
;;; Fact-ids: Name FStar.Set.disjoint_not_in_both; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(116,16-116,32); use=FStar.Set.fsti(116,16-116,32)
      (Valid
       ;; def=FStar.Set.fsti(116,16-116,32); use=FStar.Set.fsti(116,16-116,32)
       (FStar.Set.disjoint @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(117,15-117,90); use=FStar.Set.fsti(117,15-117,90)
     (forall ((@x3 Term))
      (! (implies
        (and
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(117,65-117,73); use=FStar.Set.fsti(117,65-117,73)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x1)))
        ;; def=FStar.Set.fsti(117,78-117,89); use=FStar.Set.fsti(117,78-117,89)
        (not
         ;; def=FStar.Set.fsti(117,79-117,89); use=FStar.Set.fsti(117,79-117,89)
         (BoxBool_proj_0 (FStar.Set.mem @x0 @x3 @x2))))
       :pattern ((FStar.Set.mem @x0 @x3 @x1))
       :pattern ((FStar.Set.mem @x0 @x3 @x2))
       :qid lemma_FStar.Set.disjoint_not_in_both.1)))
    :pattern ((FStar.Set.disjoint @x0 @x1 @x2))
    :qid lemma_FStar.Set.disjoint_not_in_both))
  :named lemma_FStar.Set.disjoint_not_in_both))
; Lemma: FStar.Set.lemma_equal_elim
;;; Fact-ids: Name FStar.Set.lemma_equal_elim; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
      (Valid
       ;; def=FStar.Set.fsti(105,14-105,27); use=FStar.Set.fsti(105,14-105,27)
       (FStar.Set.equal @x0 @x1 @x2)))
     ;; def=FStar.Set.fsti(106,14-106,24); use=FStar.Set.fsti(106,14-106,24)
     (= @x1 @x2))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_elim))
  :named lemma_FStar.Set.lemma_equal_elim))
; Lemma: FStar.Set.lemma_equal_intro
;;; Fact-ids: Name FStar.Set.lemma_equal_intro; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(100,15-100,46); use=FStar.Set.fsti(100,15-100,46)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=FStar.Set.fsti(100,26-100,45); use=FStar.Set.fsti(100,26-100,45)
         (= (FStar.Set.mem @x0 @x3 @x1) (FStar.Set.mem @x0 @x3 @x2)))
        :qid lemma_FStar.Set.lemma_equal_intro.1)))
     ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
     (Valid
      ;; def=FStar.Set.fsti(101,13-101,26); use=FStar.Set.fsti(101,13-101,26)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_intro))
  :named lemma_FStar.Set.lemma_equal_intro))
; Lemma: FStar.Set.lemma_equal_refl
;;; Fact-ids: Name FStar.Set.lemma_equal_refl; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0))
      ;; def=FStar.Set.fsti(110,14-110,24); use=FStar.Set.fsti(110,14-110,24)
      (= @x1 @x2))
     ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
     (Valid
      ;; def=FStar.Set.fsti(111,14-111,27); use=FStar.Set.fsti(111,14-111,27)
      (FStar.Set.equal @x0 @x1 @x2)))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid lemma_FStar.Set.lemma_equal_refl))
  :named lemma_FStar.Set.lemma_equal_refl))
; Lemma: FStar.Set.mem_intersect
;;; Fact-ids: Name FStar.Set.mem_intersect; Namespace FStar.Set
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (FStar.Set.set @x0))
      (HasType @x3 (FStar.Set.set @x0)))
     ;; def=FStar.Set.fsti(76,12-76,62); use=FStar.Set.fsti(76,12-76,62)
     (=
      (FStar.Set.mem @x0 @x1 (FStar.Set.intersect @x0 @x2 @x3))
      (Prims.op_AmpAmp (FStar.Set.mem @x0 @x1 @x2) (FStar.Set.mem @x0 @x1 @x3))))
    :pattern ((FStar.Set.mem @x0 @x1 (FStar.Set.intersect @x0 @x2 @x3)))
    :qid lemma_FStar.Set.mem_intersect))
  :named lemma_FStar.Set.mem_intersect))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_1 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_2 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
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
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(222,12-222,35); use=FStar.OrdSet.fst(222,12-222,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x2)
      ;; def=FStar.OrdSet.fst(222,17-222,33); use=FStar.OrdSet.fst(222,17-222,33)
      (BoxBool_proj_0 (FStar.OrdSet.sorted @x2 @x3 (Prims.Cons U_zero @x2 @x1 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_786ee5344b17c46dfc4caae20f45c0d4))
  :named refinement_interpretation_Tm_refine_786ee5344b17c46dfc4caae20f45c0d4))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(168,4-175,27); use=FStar.OrdSet.fst(168,4-175,27)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9930e659f44418723e7e63cf975db57b @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2 U_zero U_zero (FStar.OrdSet.ordset @x2 @x3) Prims.bool))
      (BoxBool_proj_0
       (Prims.op_AmpAmp
        (Prims.op_AmpAmp
         (Prims.op_AmpAmp
          (Prims.op_LessThanOrEqual
           (FStar.OrdSet.size_
            @x2
            @x3
            (FStar.Pervasives.Native.fst U_zero U_zero (FStar.OrdSet.ordset @x2 @x3) Prims.bool @x1))
           (FStar.OrdSet.size_ @x2 @x3 @x4))
          (Prims.op_Negation
           (FStar.OrdSet.mem
            @x2
            @x3
            @x5
            (FStar.Pervasives.Native.fst U_zero U_zero (FStar.OrdSet.ordset @x2 @x3) Prims.bool @x1))))
         (FStar.OrdSet.subset_
          @x2
          @x3
          (FStar.Pervasives.Native.fst U_zero U_zero (FStar.OrdSet.ordset @x2 @x3) Prims.bool @x1)
          @x4))
        (Prims.op_Equality
         Prims.bool
         (FStar.Pervasives.Native.snd U_zero U_zero (FStar.OrdSet.ordset @x2 @x3) Prims.bool @x1)
         (FStar.OrdSet.mem @x2 @x3 @x5 @x4))))
      (BoxBool_proj_0
       (let
         ((@lb6
           (FStar.Pervasives.Native.fst U_zero U_zero (FStar.OrdSet.ordset @x2 @x3) Prims.bool @x1)))
        (ite
         (is-Prims.Nil @lb6)
         (BoxBool true)
         (ite
          (is-Prims.Cons @lb6)
          (FStar.OrdSet.sorted
           @x2
           @x3
           (Prims.Cons
            U_zero
            @x2
            @x5
            (FStar.Pervasives.Native.fst U_zero U_zero (FStar.OrdSet.ordset @x2 @x3) Prims.bool @x1)))
          Tm_unit))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9930e659f44418723e7e63cf975db57b @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9930e659f44418723e7e63cf975db57b))
  :named refinement_interpretation_Tm_refine_9930e659f44418723e7e63cf975db57b))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,56-224,4); use=FStar.OrdSet.fst(220,56-224,4)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.OrdSet.ordset @x2 @x3))
      ;; def=FStar.OrdSet.fst(221,4-221,48); use=FStar.OrdSet.fst(221,4-221,48)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x2)
         ;; def=FStar.OrdSet.fst(221,15-221,47); use=FStar.OrdSet.fst(221,15-221,47)
         (=
          (FStar.OrdSet.mem @x2 @x3 @x6 @x1)
          (Prims.op_AmpAmp (FStar.OrdSet.mem @x2 @x3 @x6 @x4) (FStar.OrdSet.mem @x2 @x3 @x6 @x5))))
        :qid refinement_interpretation_Tm_refine_9f91219a7ace45b86e296af0e88aa224.1))
      ;; def=FStar.OrdSet.fst(222,4-222,53); use=FStar.OrdSet.fst(222,4-222,53)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x2 @x3 @x4))
         ;; def=FStar.OrdSet.fst(222,37-222,52); use=FStar.OrdSet.fst(222,37-222,52)
         (BoxBool_proj_0 (FStar.OrdSet.sorted @x2 @x3 (Prims.Cons U_zero @x2 @x6 @x1))))
        :qid refinement_interpretation_Tm_refine_9f91219a7ace45b86e296af0e88aa224.2))
      ;; def=FStar.OrdSet.fst(223,4-223,53); use=FStar.OrdSet.fst(223,4-223,53)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x2 @x3 @x5))
         ;; def=FStar.OrdSet.fst(223,37-223,52); use=FStar.OrdSet.fst(223,37-223,52)
         (BoxBool_proj_0 (FStar.OrdSet.sorted @x2 @x3 (Prims.Cons U_zero @x2 @x6 @x1))))
        :qid refinement_interpretation_Tm_refine_9f91219a7ace45b86e296af0e88aa224.3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9f91219a7ace45b86e296af0e88aa224))
  :named refinement_interpretation_Tm_refine_9f91219a7ace45b86e296af0e88aa224))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(222,12-222,35); use=FStar.OrdSet.fst(222,12-222,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_786ee5344b17c46dfc4caae20f45c0d4 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_786ee5344b17c46dfc4caae20f45c0d4))
  :named refinement_kinding_Tm_refine_786ee5344b17c46dfc4caae20f45c0d4))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(168,4-175,27); use=FStar.OrdSet.fst(168,4-175,27)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_9930e659f44418723e7e63cf975db57b @x0 @x1 @x2 @x3)
     (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType
       (Tm_refine_9930e659f44418723e7e63cf975db57b @x0 @x1 @x2 @x3)
       (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_9930e659f44418723e7e63cf975db57b))
  :named refinement_kinding_Tm_refine_9930e659f44418723e7e63cf975db57b))
; refinement kinding
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,56-224,4); use=FStar.OrdSet.fst(220,56-224,4)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9f91219a7ace45b86e296af0e88aa224))
  :named refinement_kinding_Tm_refine_9f91219a7ace45b86e296af0e88aa224))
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
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(167,8-167,33); use=FStar.OrdSet.fst(167,8-167,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (HasType
      (FStar.OrdSet.remove_until_greater_than.fuel_instrumented @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_9930e659f44418723e7e63cf975db57b @x1 @x2 @x4 @x3)))
    :pattern ((FStar.OrdSet.remove_until_greater_than.fuel_instrumented @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.remove_until_greater_than.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,8-220,23); use=FStar.OrdSet.fst(220,8-220,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (HasType
      (FStar.OrdSet.smart_intersect.fuel_instrumented @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.OrdSet.smart_intersect.fuel_instrumented @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.OrdSet.smart_intersect.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.smart_intersect.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSet.subset'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(149,8-149,15); use=FStar.OrdSet.fst(149,8-149,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (FStar.OrdSet.cmp @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
     (HasType (FStar.OrdSet.subset_.fuel_instrumented @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.OrdSet.subset_.fuel_instrumented @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.OrdSet.subset_.fuel_instrumented))
  :named token_correspondence_FStar.OrdSet.subset_.fuel_instrumented))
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
; free var typing
;;; Fact-ids: Name FStar.OrdSet.intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(248,4-248,13); use=FStar.OrdSet.fst(248,4-248,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.intersect @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.intersect))
  :named typing_FStar.OrdSet.intersect))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.remove_until_greater_than; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(167,8-167,33); use=FStar.OrdSet.fst(167,8-167,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType
      (FStar.OrdSet.remove_until_greater_than @x0 @x1 @x2 @x3)
      (Tm_refine_9930e659f44418723e7e63cf975db57b @x0 @x1 @x3 @x2)))
    :pattern ((FStar.OrdSet.remove_until_greater_than @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.remove_until_greater_than))
  :named typing_FStar.OrdSet.remove_until_greater_than))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.size'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(139,4-139,9); use=FStar.OrdSet.fst(139,4-139,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.size_ @x0 @x1 @x2) Prims.nat))
    :pattern ((FStar.OrdSet.size_ @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.size_))
  :named typing_FStar.OrdSet.size_))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.smart_intersect; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(220,8-220,23); use=FStar.OrdSet.fst(220,8-220,23)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType
      (FStar.OrdSet.smart_intersect @x0 @x1 @x2 @x3)
      (Tm_refine_9f91219a7ace45b86e296af0e88aa224 @x0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdSet.smart_intersect @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.smart_intersect))
  :named typing_FStar.OrdSet.smart_intersect))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.subset'; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fst(149,8-149,15); use=FStar.OrdSet.fst(149,8-149,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.subset_ @x0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.OrdSet.subset_ @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.subset_))
  :named typing_FStar.OrdSet.subset_))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
; free var typing
;;; Fact-ids: Name FStar.Set.disjoint; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(46,4-46,12); use=FStar.Set.fsti(46,4-46,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.disjoint @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.disjoint @x0 @x1 @x2))
    :qid typing_FStar.Set.disjoint))
  :named typing_FStar.Set.disjoint))
; free var typing
;;; Fact-ids: Name FStar.Set.equal; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(24,4-24,9); use=FStar.Set.fsti(24,4-24,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.equal @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Set.equal @x0 @x1 @x2))
    :qid typing_FStar.Set.equal))
  :named typing_FStar.Set.equal))
; free var typing
;;; Fact-ids: Name FStar.Set.intersect; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(40,4-40,13); use=FStar.Set.fsti(40,4-40,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Set.set @x0))
      (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.intersect @x0 @x1 @x2) (FStar.Set.set @x0)))
    :pattern ((FStar.Set.intersect @x0 @x1 @x2))
    :qid typing_FStar.Set.intersect))
  :named typing_FStar.Set.intersect))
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
; free var typing
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_LessThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid typing_Prims.op_LessThanOrEqual))
  :named typing_Prims.op_LessThanOrEqual))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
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
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s1: FStar.OrdSet.ordset a f)
;   (s2: FStar.OrdSet.ordset a f).
;   Prims.hasEq (FStar.OrdSet.ordset a f) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.OrdSet.ordset a f ==>
;       (forall (any_result: Prims.bool).
;           FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty == any_result ==>
;           (forall (any_result: Prims.prop).
;               FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty == any_result ==>
;               Prims.hasEq (FStar.OrdSet.ordset a f)))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty /\
;       (forall (pure_result: Prims.unit).
;           FStar.Set.disjoint (FStar.OrdSet.as_set s1) (FStar.OrdSet.as_set s2) ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_as_set_disjoint_right’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(762,20-762,29)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(763,57-763,59)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(763,57-763,59)
         (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSet.fst(763,57-763,59)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSet.fst(763,57-763,59)
           (= @x4 (FStar.OrdSet.ordset @x0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(763,57-763,59)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.bool)
              ;; def=Prims.fst(165,9-165,10); use=FStar.OrdSet.fst(763,57-763,59)
              (=
               (Prims.op_Equality
                (FStar.OrdSet.ordset @x0 @x1)
                (FStar.OrdSet.intersect @x0 @x1 @x2 @x3)
                (FStar.OrdSet.empty @x0 @x1))
               @x5))
             ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(763,57-763,59)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.prop)
                 ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.OrdSet.fst(763,57-763,59)
                 (=
                  (Prims.b2t
                   (Prims.op_Equality
                    (FStar.OrdSet.ordset @x0 @x1)
                    (FStar.OrdSet.intersect @x0 @x1 @x2 @x3)
                    (FStar.OrdSet.empty @x0 @x1)))
                  @x6))
                ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(762,4-762,9)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(763,57-763,59)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(763,57-763,59)
                  (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.OrdSet.fst(762,20-762,43); use=FStar.OrdSet.fst(763,57-763,59)
           (= (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.empty @x0 @x1))
           ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(763,57-763,59)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_3 (HasType @x5 Prims.unit))
               ;; def=FStar.OrdSet.fst(763,19-763,53); use=FStar.OrdSet.fst(763,57-763,59)
               (or
                label_4
                ;; def=FStar.OrdSet.fst(763,19-763,53); use=FStar.OrdSet.fst(763,57-763,59)
                (Valid
                 ;; def=FStar.OrdSet.fst(763,19-763,53); use=FStar.OrdSet.fst(763,57-763,59)
                 (FStar.Set.disjoint
                  @x0
                  (FStar.OrdSet.as_set @x0 @x1 @x2)
                  (FStar.OrdSet.as_set @x0 @x1 @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(763,57-763,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(763,57-763,59)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(763,57-763,59)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(763,57-763,59)
                (ApplyTT @x4 @x5)))
             :qid @query.5)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x4 @x5)))
            :qid @query.6)))
         :qid @query.4))))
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

; QUERY ID: (FStar.OrdSet.lemma_as_set_disjoint_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; free var typing
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_da7d939f1948af78f492a48e7c533700 (Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(768,19-768,64); use=FStar.OrdSet.fst(767,45-769,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_da7d939f1948af78f492a48e7c533700 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_da7d939f1948af78f492a48e7c533700 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_da7d939f1948af78f492a48e7c533700))
  :named refinement_kinding_Tm_refine_da7d939f1948af78f492a48e7c533700))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(768,19-768,64); use=FStar.OrdSet.fst(767,45-769,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_da7d939f1948af78f492a48e7c533700 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.OrdSet.fst(767,45-769,33)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.OrdSet.fst(767,45-769,33)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.OrdSet.fst(768,25-768,64); use=FStar.OrdSet.fst(767,45-769,33)
           (iff
            ;; def=FStar.OrdSet.fst(768,26-768,44); use=FStar.OrdSet.fst(767,45-769,33)
            (BoxBool_proj_0 (FStar.Set.mem @x2 @x3 (FStar.OrdSet.as_set @x2 @x4 @x5)))
            ;; def=FStar.OrdSet.fst(768,50-768,63); use=FStar.OrdSet.fst(767,45-769,33)
            (BoxBool_proj_0 (FStar.OrdSet.mem @x2 @x4 @x3 @x5))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.OrdSet.fst(767,45-769,33)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.OrdSet.fst(767,45-769,33)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_da7d939f1948af78f492a48e7c533700.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_da7d939f1948af78f492a48e7c533700 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_da7d939f1948af78f492a48e7c533700))
  :named refinement_interpretation_Tm_refine_da7d939f1948af78f492a48e7c533700))
; haseq for Tm_refine_da7d939f1948af78f492a48e7c533700
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(768,19-768,64); use=FStar.OrdSet.fst(767,45-769,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_da7d939f1948af78f492a48e7c533700 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_da7d939f1948af78f492a48e7c533700 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_da7d939f1948af78f492a48e7c533700))
  :named haseqTm_refine_da7d939f1948af78f492a48e7c533700))
; p: a -> q: ordset a f -> Lemma (ensures S.mem p (as_set q) <==> mem p q)
(declare-fun Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 (Term Term) Term)
; kinding_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(343,38-343,48); use=FStar.OrdSet.fst(767,45-769,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85))
  :named kinding_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(343,38-343,48); use=FStar.OrdSet.fst(767,45-769,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 @x2 @x3)))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85))
  :named FStar.OrdSet_pre_typing_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85))
; interpretation_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fsti(343,38-343,48); use=FStar.OrdSet.fst(767,45-769,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 @x1 @x2))
     (and
      ;; def=FStar.OrdSet.fsti(343,38-343,48); use=FStar.OrdSet.fst(767,45-769,33)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (Tm_refine_da7d939f1948af78f492a48e7c533700 @x1 @x3 @x2 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.OrdSet_interpretation_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fsti(343,38-343,48); use=FStar.OrdSet.fst(767,45-769,33)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 @x1 @x2)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85))
  :named FStar.OrdSet_interpretation_Tm_arrow_d62b3fa5f086b6d445c0812035a12d85))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s1: FStar.OrdSet.ordset a f)
;   (s2: FStar.OrdSet.ordset a f).
;   (forall (_: Prims.squash (FStar.Set.disjoint (FStar.OrdSet.as_set s1) (FStar.OrdSet.as_set s2))).
;       (* - Could not prove post-condition *) Prims.hasEq (FStar.OrdSet.ordset a f)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       FStar.Set.disjoint (FStar.OrdSet.as_set s1) (FStar.OrdSet.as_set s2) /\
;       (forall (pure_result: Prims.unit).
;           FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty ==> p pure_result) ==>
;       (forall (p: a) (q: FStar.OrdSet.ordset a f).
;           (* - Could not prove post-condition *)
;           forall (p: Prims.pure_post Prims.unit).
;             (forall (pure_result: Prims.unit).
;                 (FStar.Set.mem p (FStar.OrdSet.as_set q) <==> FStar.OrdSet.mem p q) ==>
;                 p pure_result) ==>
;             (forall (any_result: Prims.unit). p any_result)) /\
;       (forall (any_result:
;           (p: a -> q: FStar.OrdSet.ordset a f
;               -> FStar.Pervasives.Lemma
;                 (ensures FStar.Set.mem p (FStar.OrdSet.as_set q) <==> FStar.OrdSet.mem p q)))
;           (pure_result: Prims.unit).
;           (forall (x: a) (y: FStar.OrdSet.ordset a f).
;               FStar.Set.mem x (FStar.OrdSet.as_set y) <==> FStar.OrdSet.mem x y) ==>
;           p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_as_set_disjoint_left’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.OrdSet.fst(767,45-769,33); use=FStar.OrdSet.fst(767,45-769,33)
       (forall ((@x4 Term))
        (! (implies
          (HasType
           @x4
           (Prims.squash
            (FStar.Set.disjoint
             @x0
             (FStar.OrdSet.as_set @x0 @x1 @x2)
             (FStar.OrdSet.as_set @x0 @x1 @x3))))
          ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(767,19-767,28)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(767,45-769,33)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(767,45-769,33)
            (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.OrdSet.fst(766,20-766,54); use=FStar.OrdSet.fst(767,45-769,33)
           (Valid
            ;; def=FStar.OrdSet.fst(766,20-766,54); use=FStar.OrdSet.fst(767,45-769,33)
            (FStar.Set.disjoint
             @x0
             (FStar.OrdSet.as_set @x0 @x1 @x2)
             (FStar.OrdSet.as_set @x0 @x1 @x3)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(767,45-769,33)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=FStar.OrdSet.fst(767,19-767,42); use=FStar.OrdSet.fst(767,45-769,33)
               (or
                label_3
                ;; def=FStar.OrdSet.fst(767,19-767,42); use=FStar.OrdSet.fst(767,45-769,33)
                (= (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.empty @x0 @x1))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(767,45-769,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(767,45-769,33)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(767,45-769,33)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(767,45-769,33)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(767,45-769,33)
          (and
           ;; def=FStar.OrdSet.fst(767,45-769,33); use=FStar.OrdSet.fst(767,45-769,33)
           (forall ((@x5 Term) (@x6 Term))
            (! (implies
              (and (HasType @x5 @x0) (HasType @x6 (FStar.OrdSet.ordset @x0 @x1)))
              ;; def=Prims.fst(373,4-373,44); use=FStar.OrdSet.fst(767,45-769,33)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(768,67-768,69)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (or label_4 (HasType @x8 Prims.unit))
                      ;; def=FStar.OrdSet.fst(768,25-768,64); use=FStar.OrdSet.fst(768,67-768,69)
                      (or
                       label_5
                       ;; def=FStar.OrdSet.fst(768,25-768,64); use=FStar.OrdSet.fst(768,67-768,69)
                       (iff
                        ;; def=FStar.OrdSet.fst(768,26-768,44); use=FStar.OrdSet.fst(768,67-768,69)
                        (BoxBool_proj_0 (FStar.Set.mem @x0 @x5 (FStar.OrdSet.as_set @x0 @x1 @x6)))
                        ;; def=FStar.OrdSet.fst(768,50-768,63); use=FStar.OrdSet.fst(768,67-768,69)
                        (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x1 @x5 @x6)))))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(768,67-768,69)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(768,67-768,69)
                      (ApplyTT @x7 @x8)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(768,67-768,69)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(768,67-768,69)
                       (ApplyTT @x7 @x8)))
                    :qid @query.6)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(767,45-769,33)
                 (forall ((@x8 Term))
                  (! (implies
                    (HasType @x8 Prims.unit)
                    ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(767,45-769,33)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSet.fst(767,45-769,33)
                     (ApplyTT @x7 @x8)))
                   :qid @query.7)))
                :qid @query.5)))
             :qid @query.4))
           ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(767,45-769,33)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 (Tm_arrow_d62b3fa5f086b6d445c0812035a12d85 @x0 @x1))
              ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(769,12-769,26)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.unit)
                  ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.OrdSet.fst(769,12-769,26)
                  (forall ((@x7 Term) (@x8 Term))
                   (! (implies
                     (and (HasType @x7 @x0) (HasType @x8 (FStar.OrdSet.ordset @x0 @x1)))
                     ;; def=FStar.OrdSet.fst(768,25-768,64); use=FStar.OrdSet.fst(769,12-769,26)
                     (iff
                      ;; def=FStar.OrdSet.fst(768,26-768,44); use=FStar.OrdSet.fst(769,12-769,26)
                      (BoxBool_proj_0 (FStar.Set.mem @x0 @x7 (FStar.OrdSet.as_set @x0 @x1 @x8)))
                      ;; def=FStar.OrdSet.fst(768,50-768,63); use=FStar.OrdSet.fst(769,12-769,26)
                      (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x1 @x7 @x8))))
                    :qid @query.10)))
                 ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(769,12-769,26)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(769,12-769,26)
                  (ApplyTT @x4 @x6)))
                :qid @query.9)))
             :qid @query.8))))
         :qid @query.2))))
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

; QUERY ID: (FStar.OrdSet.lemma_as_set_disjoint_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.OrdSet.fsti(351,4-352,55); use=FStar.OrdSet.fsti(351,4-351,9)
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
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s1: FStar.OrdSet.ordset a f)
;   (s2: FStar.OrdSet.ordset a f)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.OrdSet.ordset a f)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdSet.lemma_as_set_disjoint’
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
   ;; def=FStar.OrdSet.fsti(350,0-352,55); use=FStar.OrdSet.fsti(350,0-352,55)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(351,11-351,20)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(351,11-351,20)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fsti(351,11-351,20)
        (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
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

; QUERY ID: (FStar.OrdSet.lemma_as_set_disjoint, 1)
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
; x: ordset a f -> _: ordset a f -> prop
(declare-fun Tm_arrow_1720bf82b82631196b91d5271a9c0d77 (Term Term) Term)
; kinding_Tm_arrow_1720bf82b82631196b91d5271a9c0d77
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(761,46-761,56); use=FStar.OrdSet.fst(772,2-773,68)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_1720bf82b82631196b91d5271a9c0d77))
  :named kinding_Tm_arrow_1720bf82b82631196b91d5271a9c0d77))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(761,46-761,56); use=FStar.OrdSet.fst(772,2-773,68)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x2 @x3)))
    :qid FStar.OrdSet_pre_typing_Tm_arrow_1720bf82b82631196b91d5271a9c0d77))
  :named FStar.OrdSet_pre_typing_Tm_arrow_1720bf82b82631196b91d5271a9c0d77))
; interpretation_Tm_arrow_1720bf82b82631196b91d5271a9c0d77
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(761,46-761,56); use=FStar.OrdSet.fst(772,2-773,68)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x1 @x2))
     (and
      ;; def=FStar.OrdSet.fst(761,46-761,56); use=FStar.OrdSet.fst(772,2-773,68)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.OrdSet.ordset @x1 @x2))
          (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.OrdSet_interpretation_Tm_arrow_1720bf82b82631196b91d5271a9c0d77.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSet.fst(761,46-761,56); use=FStar.OrdSet.fst(772,2-773,68)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (FStar.OrdSet.ordset @x1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSet_interpretation_Tm_arrow_1720bf82b82631196b91d5271a9c0d77.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x1 @x2)))
    :qid FStar.OrdSet_interpretation_Tm_arrow_1720bf82b82631196b91d5271a9c0d77))
  :named FStar.OrdSet_interpretation_Tm_arrow_1720bf82b82631196b91d5271a9c0d77))


(declare-fun Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9 (Term Term) Term)
; typing_Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(767,19-767,42); use=FStar.OrdSet.fst(773,29-773,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9 @x0 @x1)
     (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x0 @x1))
    :pattern ((Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9 @x0 @x1))
    :qid typing_Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9))
  :named typing_Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9))
; interpretation_Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSet.fst(767,19-767,42); use=FStar.OrdSet.fst(773,29-773,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9 @x2 @x3) @x0) @x1)
     (Prims.b2t
      (Prims.op_Equality
       (FStar.OrdSet.ordset @x2 @x3)
       (FStar.OrdSet.intersect @x2 @x3 @x0 @x1)
       (FStar.OrdSet.empty @x2 @x3))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9 @x2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9))
  :named interpretation_Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9))


; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s1: FStar.OrdSet.ordset a f)
;   (s2: FStar.OrdSet.ordset a f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty <==>
;           FStar.Set.disjoint (FStar.OrdSet.as_set s1) (FStar.OrdSet.as_set s2)) ==>
;         p pure_result) ==>
;     (forall (s1: FStar.OrdSet.ordset a f) (s2: FStar.OrdSet.ordset a f).
;         (* - Could not prove post-condition *) Prims.hasEq (FStar.OrdSet.ordset a f)) /\
;     (forall (any_result: (x: FStar.OrdSet.ordset a f -> _: FStar.OrdSet.ordset a f -> Prims.prop)).
;         (fun s1 s2 -> FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty) == any_result ==>
;         (forall (pure_result: Prims.unit).
;             (FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty ==>
;               FStar.Set.disjoint (FStar.OrdSet.as_set s1) (FStar.OrdSet.as_set s2)) ==>
;             (forall (s1: FStar.OrdSet.ordset a f) (s2: FStar.OrdSet.ordset a f).
;                 (* - Could not prove post-condition *) Prims.hasEq (FStar.OrdSet.ordset a f)) /\
;             (forall (any_result:
;                 (x: FStar.OrdSet.ordset a f -> _: FStar.OrdSet.ordset a f -> Prims.prop)).
;                 (fun s1 s2 -> FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty) == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     (FStar.Set.disjoint (FStar.OrdSet.as_set s1) (FStar.OrdSet.as_set s2) ==>
;                       FStar.OrdSet.intersect s1 s2 = FStar.OrdSet.empty) ==>
;                     p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_as_set_disjoint’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(772,2-773,68)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.OrdSet.fsti(351,10-351,75); use=FStar.OrdSet.fst(772,2-773,68)
              (or
               label_2
               ;; def=FStar.OrdSet.fsti(351,10-351,75); use=FStar.OrdSet.fst(772,2-773,68)
               (iff
                ;; def=FStar.OrdSet.fsti(351,11-351,34); use=FStar.OrdSet.fst(772,2-773,68)
                (= (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.empty @x0 @x1))
                ;; def=FStar.OrdSet.fsti(351,40-351,74); use=FStar.OrdSet.fst(772,2-773,68)
                (Valid
                 ;; def=FStar.OrdSet.fsti(351,40-351,74); use=FStar.OrdSet.fst(772,2-773,68)
                 (FStar.Set.disjoint
                  @x0
                  (FStar.OrdSet.as_set @x0 @x1 @x2)
                  (FStar.OrdSet.as_set @x0 @x1 @x3))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(772,2-773,68)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(772,2-773,68)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(772,2-773,68)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(772,2-773,68)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(772,2-773,68)
         (and
          ;; def=FStar.OrdSet.fst(772,2-773,68); use=FStar.OrdSet.fst(772,2-773,68)
          (forall ((@x5 Term) (@x6 Term))
           (! (implies
             (and
              (HasType @x5 (FStar.OrdSet.ordset @x0 @x1))
              (HasType @x6 (FStar.OrdSet.ordset @x0 @x1)))
             ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(772,29-772,56)
             (or
              label_3
              ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(772,29-772,56)
              (Valid
               ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(772,29-772,56)
               (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(772,2-773,68)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x0 @x1))
              ;; def=FStar.Classical.fsti(58,8-58,9); use=FStar.OrdSet.fst(772,2-773,68)
              (= (Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9 @x0 @x1) @x5))
             ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(772,12-772,27)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.unit)
                 ;; def=FStar.Classical.fsti(62,12-62,29); use=FStar.OrdSet.fst(772,12-772,27)
                 (implies
                  ;; def=FStar.OrdSet.fst(762,20-762,43); use=FStar.OrdSet.fst(772,12-772,27)
                  (= (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.empty @x0 @x1))
                  ;; def=FStar.OrdSet.fst(763,19-763,53); use=FStar.OrdSet.fst(772,12-772,27)
                  (Valid
                   ;; def=FStar.OrdSet.fst(763,19-763,53); use=FStar.OrdSet.fst(772,12-772,27)
                   (FStar.Set.disjoint
                    @x0
                    (FStar.OrdSet.as_set @x0 @x1 @x2)
                    (FStar.OrdSet.as_set @x0 @x1 @x3)))))
                ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSet.fst(772,2-773,68)
                (and
                 ;; def=FStar.OrdSet.fst(772,2-773,68); use=FStar.OrdSet.fst(772,2-773,68)
                 (forall ((@x7 Term) (@x8 Term))
                  (! (implies
                    (and
                     (HasType @x7 (FStar.OrdSet.ordset @x0 @x1))
                     (HasType @x8 (FStar.OrdSet.ordset @x0 @x1)))
                    ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(773,29-773,55)
                    (or
                     label_4
                     ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(773,29-773,55)
                     (Valid
                      ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSet.fst(773,29-773,55)
                      (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))))
                   :qid @query.6))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSet.fst(772,2-773,68)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 (Tm_arrow_1720bf82b82631196b91d5271a9c0d77 @x0 @x1))
                     ;; def=FStar.Classical.fsti(58,11-58,12); use=FStar.OrdSet.fst(772,2-773,68)
                     (= (Tm_abs_6508a2ab8e3f3d5faa32f35ad44930a9 @x0 @x1) @x7))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSet.fst(773,12-773,27)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 Prims.unit)
                        ;; def=FStar.Classical.fsti(62,12-62,29); use=FStar.OrdSet.fst(773,12-773,27)
                        (implies
                         ;; def=FStar.OrdSet.fst(766,20-766,54); use=FStar.OrdSet.fst(773,12-773,27)
                         (Valid
                          ;; def=FStar.OrdSet.fst(766,20-766,54); use=FStar.OrdSet.fst(773,12-773,27)
                          (FStar.Set.disjoint
                           @x0
                           (FStar.OrdSet.as_set @x0 @x1 @x2)
                           (FStar.OrdSet.as_set @x0 @x1 @x3)))
                         ;; def=FStar.OrdSet.fst(767,19-767,42); use=FStar.OrdSet.fst(773,12-773,27)
                         (= (FStar.OrdSet.intersect @x0 @x1 @x2 @x3) (FStar.OrdSet.empty @x0 @x1))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(773,12-773,27)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSet.fst(773,12-773,27)
                        (ApplyTT @x4 @x8)))
                      :qid @query.8)))
                   :qid @query.7))))
               :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdSet.lemma_as_set_disjoint, 2)
; STATUS: unsat
