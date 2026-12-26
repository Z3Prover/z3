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

(declare-fun FStar.OrdSet.choose (Term Term Term) Term)
(declare-fun FStar.OrdSet.cmp (Term) Term)
(declare-fun FStar.OrdSet.empty (Term Term) Term)
(declare-fun FStar.OrdSet.mem (Term Term Term Term) Term)
(declare-fun FStar.OrdSet.ordset (Term Term) Term)
(declare-fun FStar.OrdSet.remove (Term Term Term Term) Term)
(declare-fun FStar.OrdSet.singleton (Term Term Term) Term)
(declare-fun FStar.OrdSet.size (Term Term Term) Term)
(declare-fun FStar.OrdSet.total_order (Term Term) Term)
(declare-fun FStar.OrdSet.union (Term Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.None (Universe Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.None_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.None_@a (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Some (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@v (Term) Term)
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 (Term Term Term Term) Term)
(declare-fun Tm_abs_41df18bdc27f65559c03246730a77806 (Term Term Term) Term)
(declare-fun Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 (Term Term Term) Term)
(declare-fun Tm_abs_5095a085bf07aa102711fdc794a10d40 (Term Term) Term)
(declare-fun Tm_abs_86c2232049ba98db42e8f6d360efe23f (Term Term) Term)
(declare-fun Tm_abs_899358da1b845bf0f36f70489dce0c1b (Term Term Term) Term)
(declare-fun Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 (Term Term) Term)
; x: a -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_ab7002f28034b3367f374997a0b53d50 (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 108)
  (=
   __@x0
   (FStar.Pervasives.Native.None
    (FStar.Pervasives.Native.None_@0 __@x0)
    (FStar.Pervasives.Native.None_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Some ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Pervasives.Native.Some
    (FStar.Pervasives.Native.Some_@0 __@x0)
    (FStar.Pervasives.Native.Some_@a __@x0)
    (FStar.Pervasives.Native.Some_@v __@x0)))))
; interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e))
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,13-49,14); use=FStar.Set.fsti(49,31-50,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.Set.fsti(49,13-49,14); use=FStar.Set.fsti(49,31-50,10)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Set_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.Set_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.Set_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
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
; Assumption: FStar.Pervasives.Native.option__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.option__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      :qid assumption_FStar.Pervasives.Native.option__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.option__uu___haseq))
  :named assumption_FStar.Pervasives.Native.option__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 108 (Term_constr_id (FStar.Pervasives.Native.None @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.None))
  :named constructor_distinct_FStar.Pervasives.Native.None))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 113 (Term_constr_id (FStar.Pervasives.Native.Some @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Native.Some))
  :named constructor_distinct_FStar.Pervasives.Native.Some))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.option))
  :named constructor_distinct_FStar.Pervasives.Native.option))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x3)))
    :qid data_elim_FStar.Pervasives.Native.None))
  :named data_elim_FStar.Pervasives.Native.None))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid data_elim_FStar.Pervasives.Native.Some))
  :named data_elim_FStar.Pervasives.Native.Some))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.None@tok))
  :named data_typing_intro_FStar.Pervasives.Native.None@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.Some@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Some@tok))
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
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.None @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.None))
  :named disc_equation_FStar.Pervasives.Native.None))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.Some @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.Some))
  :named disc_equation_FStar.Pervasives.Native.Some))
; Equation for FStar.OrdSet.cmp
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,5-23,8); use=FStar.OrdSet.fsti(23,5-23,8)
  (forall ((@x0 Term))
   (! (= (FStar.OrdSet.cmp @x0) (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0))
    :pattern ((FStar.OrdSet.cmp @x0))
    :qid equation_FStar.OrdSet.cmp))
  :named equation_FStar.OrdSet.cmp))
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
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3))
     (or
      (and
       (is-FStar.Pervasives.Native.None @x1)
       (= @u2 (FStar.Pervasives.Native.None_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.None_@a @x1)))
      (and
       (is-FStar.Pervasives.Native.Some @x1)
       (= @u2 (FStar.Pervasives.Native.Some_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.Some_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.option))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.option))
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
; haseq for Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1))))
    :qid haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.option@tok @u0))
     :pattern ((FStar.Pervasives.Native.option@tok @u0))
     :qid kinding_FStar.Pervasives.Native.option@tok))
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Pervasives.Native.option @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Pervasives.Native.option @u0 @x1))
     :qid kinding_FStar.Pervasives.Native.option@tok.1)))
  :named kinding_FStar.Pervasives.Native.option@tok))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.Set.subset; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(49,13-49,14); use=FStar.Set.fsti(49,31-50,10)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
; kinding_Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e
;;; Fact-ids: Name FStar.List.Tot.Base.compare_of_bool; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(529,23-529,54); use=FStar.List.Tot.Base.fst(529,36-530,19)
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
; Lemma: FStar.OrdSet.choose_empty
;;; Fact-ids: Name FStar.OrdSet.choose_empty; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     ;; def=FStar.OrdSet.fsti(128,52-128,88); use=FStar.OrdSet.fsti(128,52-128,88)
     (BoxBool_proj_0
      (FStar.Pervasives.Native.uu___is_None
       U_zero
       @x0
       (FStar.OrdSet.choose @x0 @x1 (FStar.OrdSet.empty @x0 @x1)))))
    :pattern ((FStar.OrdSet.choose @x0 @x1 (FStar.OrdSet.empty @x0 @x1)))
    :qid lemma_FStar.OrdSet.choose_empty))
  :named lemma_FStar.OrdSet.choose_empty))
; Lemma: FStar.OrdSet.choose_s
;;; Fact-ids: Name FStar.OrdSet.choose_s; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (not
       (BoxBool_proj_0
        (Prims.op_Equality (FStar.OrdSet.ordset @x0 @x1) @x2 (FStar.OrdSet.empty @x0 @x1)))))
     ;; def=FStar.OrdSet.fsti(134,32-136,93); use=FStar.OrdSet.fsti(134,32-136,93)
     (and
      ;; def=FStar.OrdSet.fsti(134,33-134,55); use=FStar.OrdSet.fsti(134,33-134,55)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some U_zero @x0 (FStar.OrdSet.choose @x0 @x1 @x2)))
      ;; def=FStar.OrdSet.fsti(135,33-136,92); use=FStar.OrdSet.fsti(135,33-136,92)
      (=
       @x2
       (FStar.OrdSet.union
        @x0
        @x1
        (FStar.OrdSet.singleton
         @x0
         @x1
         (FStar.Pervasives.Native.__proj__Some__item__v U_zero @x0 (FStar.OrdSet.choose @x0 @x1 @x2)))
        (FStar.OrdSet.remove
         @x0
         @x1
         (FStar.Pervasives.Native.__proj__Some__item__v U_zero @x0 (FStar.OrdSet.choose @x0 @x1 @x2))
         @x2)))))
    :pattern ((FStar.OrdSet.choose @x0 @x1 @x2))
    :qid lemma_FStar.OrdSet.choose_s))
  :named lemma_FStar.OrdSet.choose_s))
; Lemma: FStar.OrdSet.eq_remove
;;; Fact-ids: Name FStar.OrdSet.eq_remove; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
      (not (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x1 @x2 @x3))))
     ;; def=FStar.OrdSet.fsti(147,33-147,55); use=FStar.OrdSet.fsti(147,33-147,55)
     (= @x3 (FStar.OrdSet.remove @x0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdSet.remove @x0 @x1 @x2 @x3))
    :qid lemma_FStar.OrdSet.eq_remove))
  :named lemma_FStar.OrdSet.eq_remove))
; Lemma: FStar.OrdSet.hasEq_ordset
;;; Fact-ids: Name FStar.OrdSet.hasEq_ordset; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     ;; def=FStar.OrdSet.fsti(34,38-34,58); use=FStar.OrdSet.fsti(34,38-34,58)
     (Valid
      ;; def=FStar.OrdSet.fsti(34,38-34,58); use=FStar.OrdSet.fsti(34,38-34,58)
      (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1))))
    :pattern ((Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x1)))
    :qid lemma_FStar.OrdSet.hasEq_ordset))
  :named lemma_FStar.OrdSet.hasEq_ordset))
; Lemma: FStar.OrdSet.lemma_union_symmetric
;;; Fact-ids: Name FStar.OrdSet.lemma_union_symmetric; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(328,10-328,38); use=FStar.OrdSet.fsti(328,10-328,38)
     (= (FStar.OrdSet.union @x0 @x1 @x2 @x3) (FStar.OrdSet.union @x0 @x1 @x3 @x2)))
    :pattern ((FStar.OrdSet.union @x0 @x1 @x2 @x3))
    :qid lemma_FStar.OrdSet.lemma_union_symmetric))
  :named lemma_FStar.OrdSet.lemma_union_symmetric))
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
; Lemma: FStar.OrdSet.mem_remove
;;; Fact-ids: Name FStar.OrdSet.mem_remove; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 @x0)
      (HasType @x4 (FStar.OrdSet.ordset @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(141,34-142,66); use=FStar.OrdSet.fsti(141,34-142,66)
     (=
      (FStar.OrdSet.mem @x0 @x1 @x2 (FStar.OrdSet.remove @x0 @x1 @x3 @x4))
      (Prims.op_AmpAmp
       (FStar.OrdSet.mem @x0 @x1 @x2 @x4)
       (Prims.op_Negation (Prims.op_Equality @x0 @x2 @x3)))))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x2 (FStar.OrdSet.remove @x0 @x1 @x3 @x4)))
    :qid lemma_FStar.OrdSet.mem_remove))
  :named lemma_FStar.OrdSet.mem_remove))
; Lemma: FStar.OrdSet.mem_singleton
;;; Fact-ids: Name FStar.OrdSet.mem_singleton; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 @x0))
     ;; def=FStar.OrdSet.fsti(106,37-106,80); use=FStar.OrdSet.fsti(106,37-106,80)
     (=
      (FStar.OrdSet.mem @x0 @x1 @x3 (FStar.OrdSet.singleton @x0 @x1 @x2))
      (Prims.op_Equality @x0 @x2 @x3)))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x3 (FStar.OrdSet.singleton @x0 @x1 @x2)))
    :qid lemma_FStar.OrdSet.mem_singleton))
  :named lemma_FStar.OrdSet.mem_singleton))
; Lemma: FStar.OrdSet.mem_union
;;; Fact-ids: Name FStar.OrdSet.mem_union; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x4 @x0))
     ;; def=FStar.OrdSet.fsti(111,33-112,69); use=FStar.OrdSet.fsti(111,33-112,69)
     (=
      (FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.union @x0 @x1 @x2 @x3))
      (Prims.op_BarBar (FStar.OrdSet.mem @x0 @x1 @x4 @x2) (FStar.OrdSet.mem @x0 @x1 @x4 @x3))))
    :pattern ((FStar.OrdSet.mem @x0 @x1 @x4 (FStar.OrdSet.union @x0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdSet.mem_union))
  :named lemma_FStar.OrdSet.mem_union))
; Lemma: FStar.OrdSet.size_empty
;;; Fact-ids: Name FStar.OrdSet.size_empty; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(151,50-151,90); use=FStar.OrdSet.fsti(151,50-151,90)
     (=
      (Prims.op_Equality Prims.int (FStar.OrdSet.size @x0 @x1 @x2) (BoxInt 0))
      (Prims.op_Equality (FStar.OrdSet.ordset @x0 @x1) @x2 (FStar.OrdSet.empty @x0 @x1))))
    :pattern ((FStar.OrdSet.size @x0 @x1 @x2))
    :qid lemma_FStar.OrdSet.size_empty))
  :named lemma_FStar.OrdSet.size_empty))
; Lemma: FStar.OrdSet.size_remove
;;; Fact-ids: Name FStar.OrdSet.size_remove; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
      ;; def=FStar.OrdSet.fsti(155,36-155,51); use=FStar.OrdSet.fsti(155,36-155,51)
      (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x1 @x2 @x3)))
     ;; def=FStar.OrdSet.fsti(156,35-156,85); use=FStar.OrdSet.fsti(156,35-156,85)
     (=
      (FStar.OrdSet.size @x0 @x1 @x3)
      (Prims.op_Addition
       (FStar.OrdSet.size @x0 @x1 (FStar.OrdSet.remove @x0 @x1 @x2 @x3))
       (BoxInt 1))))
    :pattern ((FStar.OrdSet.size @x0 @x1 (FStar.OrdSet.remove @x0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdSet.size_remove))
  :named lemma_FStar.OrdSet.size_remove))
; Lemma: FStar.OrdSet.size_singleton
;;; Fact-ids: Name FStar.OrdSet.size_singleton; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)) (HasType @x2 @x0))
     ;; def=FStar.OrdSet.fsti(160,54-160,90); use=FStar.OrdSet.fsti(160,54-160,90)
     (= (FStar.OrdSet.size @x0 @x1 (FStar.OrdSet.singleton @x0 @x1 @x2)) (BoxInt 1)))
    :pattern ((FStar.OrdSet.size @x0 @x1 (FStar.OrdSet.singleton @x0 @x1 @x2)))
    :qid lemma_FStar.OrdSet.size_singleton))
  :named lemma_FStar.OrdSet.size_singleton))
; Lemma: FStar.OrdSet.size_union
;;; Fact-ids: Name FStar.OrdSet.size_union; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     ;; def=FStar.OrdSet.fsti(172,35-173,84); use=FStar.OrdSet.fsti(172,35-173,84)
     (and
      (BoxBool_proj_0
       (Prims.op_GreaterThanOrEqual
        (FStar.OrdSet.size @x0 @x1 (FStar.OrdSet.union @x0 @x1 @x2 @x3))
        (FStar.OrdSet.size @x0 @x1 @x2)))
      (BoxBool_proj_0
       (Prims.op_GreaterThanOrEqual
        (FStar.OrdSet.size @x0 @x1 (FStar.OrdSet.union @x0 @x1 @x2 @x3))
        (FStar.OrdSet.size @x0 @x1 @x3)))))
    :pattern ((FStar.OrdSet.size @x0 @x1 (FStar.OrdSet.union @x0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdSet.size_union))
  :named lemma_FStar.OrdSet.size_union))
; Lemma: FStar.Pervasives.invertOption
;;; Fact-ids: Name FStar.Pervasives.invertOption; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.Pervasives.fsti(581,37-581,79); use=FStar.Pervasives.fsti(581,37-581,79)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1))
        ;; def=FStar.Pervasives.fsti(581,60-581,78); use=FStar.Pervasives.fsti(581,60-581,78)
        (or
         ;; def=FStar.Pervasives.fsti(581,60-581,67); use=FStar.Pervasives.fsti(581,60-581,67)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
         ;; def=FStar.Pervasives.fsti(581,71-581,78); use=FStar.Pervasives.fsti(581,71-581,78)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))))
       :qid lemma_FStar.Pervasives.invertOption.1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid lemma_FStar.Pervasives.invertOption))
  :named lemma_FStar.Pervasives.invertOption))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2)
     (FStar.Pervasives.Native.Some_@v @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid proj_equation_FStar.Pervasives.Native.Some_@v))
  :named proj_equation_FStar.Pervasives.Native.Some_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@0 (FStar.Pervasives.Native.None @u0 @x1)) @u0)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@0))
  :named projection_inverse_FStar.Pervasives.Native.None_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@a (FStar.Pervasives.Native.None @u0 @x1)) @x1)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@a))
  :named projection_inverse_FStar.Pervasives.Native.None_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@0 (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@0))
  :named projection_inverse_FStar.Pervasives.Native.Some_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@a (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@a))
  :named projection_inverse_FStar.Pervasives.Native.Some_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@v))
  :named projection_inverse_FStar.Pervasives.Native.Some_@v))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option @u2 @x3))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
      (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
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
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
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
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Pervasives.Native.Some @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.Native.Some))
  :named subterm_ordering_FStar.Pervasives.Native.Some))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1)
     (FStar.Pervasives.Native.option @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.Native.option@tok))
  :named token_correspondence_FStar.Pervasives.Native.option@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.choose; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(75,4-75,10); use=FStar.OrdSet.fsti(75,4-75,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.choose @x0 @x1 @x2) (FStar.Pervasives.Native.option U_zero @x0)))
    :pattern ((FStar.OrdSet.choose @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.choose))
  :named typing_FStar.OrdSet.choose))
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
;;; Fact-ids: Name FStar.OrdSet.empty; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(37,4-37,9); use=FStar.OrdSet.fsti(37,4-37,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     (HasType (FStar.OrdSet.empty @x0 @x1) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.empty @x0 @x1))
    :qid typing_FStar.OrdSet.empty))
  :named typing_FStar.OrdSet.empty))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.mem; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(42,4-42,7); use=FStar.OrdSet.fsti(42,4-42,7)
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
;;; Fact-ids: Name FStar.OrdSet.ordset; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(31,4-31,10); use=FStar.OrdSet.fsti(31,4-31,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)))
     (HasType (FStar.OrdSet.ordset @x0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.OrdSet.ordset @x0 @x1))
    :qid typing_FStar.OrdSet.ordset))
  :named typing_FStar.OrdSet.ordset))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.remove; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(76,4-76,10); use=FStar.OrdSet.fsti(76,4-76,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.remove @x0 @x1 @x2 @x3) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.remove @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.remove))
  :named typing_FStar.OrdSet.remove))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.singleton; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(83,4-83,13); use=FStar.OrdSet.fsti(83,4-83,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.OrdSet.cmp @x0)) (HasType @x2 @x0))
     (HasType (FStar.OrdSet.singleton @x0 @x1 @x2) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.singleton @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.singleton))
  :named typing_FStar.OrdSet.singleton))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.size; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(78,4-78,8); use=FStar.OrdSet.fsti(78,4-78,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.size @x0 @x1 @x2) Prims.nat))
    :pattern ((FStar.OrdSet.size @x0 @x1 @x2))
    :qid typing_FStar.OrdSet.size))
  :named typing_FStar.OrdSet.size))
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
;;; Fact-ids: Name FStar.OrdSet.union; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(72,4-72,9); use=FStar.OrdSet.fsti(72,4-72,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.union @x0 @x1 @x2 @x3) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSet.union @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.union))
  :named typing_FStar.OrdSet.union))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (HasType (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.__proj__Some__item__v))
  :named typing_FStar.Pervasives.Native.__proj__Some__item__v))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_None))
  :named typing_FStar.Pervasives.Native.uu___is_None))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_Some))
  :named typing_FStar.Pervasives.Native.uu___is_Some))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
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
(declare-fun uu___271 () Universe)
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_1 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_1
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_1 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_1))
; b : Type (Type)
(declare-fun x_b649f74a9eb3f9f760a2a847da1ad839_2 () Term)
; binder_x_b649f74a9eb3f9f760a2a847da1ad839_2
;;; Fact-ids: 
(assert
 (! (HasType x_b649f74a9eb3f9f760a2a847da1ad839_2 (Tm_type uu___271))
  :named binder_x_b649f74a9eb3f9f760a2a847da1ad839_2))
; f : FStar.OrdSet.cmp a (FStar.OrdSet.cmp a)
(declare-fun x_c5c25dca247d508510a7affacd974ee2_3 () Term)
; binder_x_c5c25dca247d508510a7affacd974ee2_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_c5c25dca247d508510a7affacd974ee2_3
   (FStar.OrdSet.cmp x_9cd1733a5204f989dbb2f01d5984df93_1))
  :named binder_x_c5c25dca247d508510a7affacd974ee2_3))
; g : _: a -> _: b -> b (_: a -> _: b -> b)
(declare-fun x_471993276f4d445e935e23695a25dc66_4 () Term)
; _: a -> _: b -> b
(declare-fun Tm_arrow_71b5245945766a95d2390a991267086f (Universe) Term)
; kinding_Tm_arrow_71b5245945766a95d2390a991267086f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_71b5245945766a95d2390a991267086f @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_71b5245945766a95d2390a991267086f @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_71b5245945766a95d2390a991267086f))
  :named kinding_Tm_arrow_71b5245945766a95d2390a991267086f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_71b5245945766a95d2390a991267086f @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_71b5245945766a95d2390a991267086f @u2)))
    :qid FStar.OrdSetProps_pre_typing_Tm_arrow_71b5245945766a95d2390a991267086f))
  :named FStar.OrdSetProps_pre_typing_Tm_arrow_71b5245945766a95d2390a991267086f))
; interpretation_Tm_arrow_71b5245945766a95d2390a991267086f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_71b5245945766a95d2390a991267086f @u1))
     (and
      ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_1)
          (HasType @x3 x_b649f74a9eb3f9f760a2a847da1ad839_2))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) x_b649f74a9eb3f9f760a2a847da1ad839_2))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_71b5245945766a95d2390a991267086f.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_71b5245945766a95d2390a991267086f.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_71b5245945766a95d2390a991267086f @u1)))
    :qid FStar.OrdSetProps_interpretation_Tm_arrow_71b5245945766a95d2390a991267086f))
  :named FStar.OrdSetProps_interpretation_Tm_arrow_71b5245945766a95d2390a991267086f))
; binder_x_471993276f4d445e935e23695a25dc66_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_471993276f4d445e935e23695a25dc66_4
   (Tm_arrow_71b5245945766a95d2390a991267086f uu___271))
  :named binder_x_471993276f4d445e935e23695a25dc66_4))
; s : FStar.OrdSet.ordset a f (FStar.OrdSet.ordset a f)
(declare-fun x_34dc71006f0a069879a6d574d22d2a15_5 () Term)
; binder_x_34dc71006f0a069879a6d574d22d2a15_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_34dc71006f0a069879a6d574d22d2a15_5
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_1 x_c5c25dca247d508510a7affacd974ee2_3))
  :named binder_x_34dc71006f0a069879a6d574d22d2a15_5))
; x : b (b)
(declare-fun x_b8503efdc3a1beca30e560126ad5fa1c_6 () Term)
; binder_x_b8503efdc3a1beca30e560126ad5fa1c_6
;;; Fact-ids: 
(assert
 (! (HasType x_b8503efdc3a1beca30e560126ad5fa1c_6 x_b649f74a9eb3f9f760a2a847da1ad839_2)
  :named binder_x_b8503efdc3a1beca30e560126ad5fa1c_6))
; _: a -> _: b -> b
(declare-fun Tm_arrow_a5c9964335f3e81032d69ad567373b78 (Term Term Universe) Term)
; kinding_Tm_arrow_a5c9964335f3e81032d69ad567373b78
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(20,11-20,25); use=FStar.OrdSetProps.fst(20,47-20,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
  :named kinding_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(20,11-20,25); use=FStar.OrdSetProps.fst(20,47-20,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x2 @x3 @u4)))
    :qid FStar.OrdSetProps_pre_typing_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
  :named FStar.OrdSetProps_pre_typing_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
; interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(20,11-20,25); use=FStar.OrdSetProps.fst(20,47-20,62)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x1 @x2 @u3))
     (and
      ;; def=FStar.OrdSetProps.fst(20,11-20,25); use=FStar.OrdSetProps.fst(20,47-20,62)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSetProps.fst(20,11-20,25); use=FStar.OrdSetProps.fst(20,47-20,62)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x1 @x2 @u3)))
    :qid FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
  :named FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
(declare-fun Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(23,2-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67))
  :named refinement_kinding_Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(23,2-27,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(23,2-27,14)
      ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(23,2-27,14)
      (Valid
       ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(23,2-27,14)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.OrdSet.size @x3 @x4 @x5)
        (FStar.OrdSet.size
         x_9cd1733a5204f989dbb2f01d5984df93_1
         x_c5c25dca247d508510a7affacd974ee2_3
         x_34dc71006f0a069879a6d574d22d2a15_5)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67))
  :named refinement_interpretation_Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67))
; haseq for Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(23,2-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a1f84a1be87b5467c3205d3ef94f9f67))
  :named haseqTm_refine_a1f84a1be87b5467c3205d3ef94f9f67))
(declare-fun FStar.OrdSetProps.fold (Universe Term Term Term Term Term Term) Term)


; _: (_: a -> _: b -> b) -> s: ordset a f -> _: _: b{size s << size s} -> Tot b
(declare-fun Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef (Universe) Term)
; kinding_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef))
  :named kinding_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef @u2)))
    :qid FStar.OrdSetProps_pre_typing_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef))
  :named FStar.OrdSetProps_pre_typing_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef))
; interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef @u1))
     (and
      ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.OrdSet.cmp @x2))
          (HasType @x5 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x2 @x3 @u1))
          (HasType @x6 (FStar.OrdSet.ordset @x2 @x4))
          (HasType @x7 (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u1 @x2 @x4 @x6 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7)
          @x3))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6) @x7))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef.2))
      ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Prims.eqtype) (HasType @x3 (Tm_type @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef.3))
      ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.OrdSet.cmp @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef.4))
      ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.OrdSet.cmp @x2))
          (HasType @x5 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x2 @x3 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef.5))
      ;; def=FStar.OrdSetProps.fst(20,11-27,14); use=FStar.OrdSetProps.fst(20,47-27,14)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.OrdSet.cmp @x2))
          (HasType @x5 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x2 @x3 @u1))
          (HasType @x6 (FStar.OrdSet.ordset @x2 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) @x6))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef @u1)))
    :qid FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef))
  :named FStar.OrdSetProps_interpretation_Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef))
(declare-fun FStar.OrdSetProps.fold@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.OrdSetProps.fold@tok @u0) @x1) @x2) @x3) @x4)
         @x5)
        @x6)
       (FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.OrdSetProps.fold@tok @u0) @x1) @x2) @x3) @x4)
          @x5)
         @x6))
      :pattern ((FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      :qid token_correspondence_FStar.OrdSetProps.fold.1))
    :pattern ((FStar.OrdSetProps.fold@tok @u0))
    :qid token_correspondence_FStar.OrdSetProps.fold))
  :named token_correspondence_FStar.OrdSetProps.fold))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall ((@u0 Universe))
   (! (HasType (FStar.OrdSetProps.fold@tok @u0) (Tm_arrow_24c4c87f2388464e2c213a53d62cb4ef @u0))
    :pattern ((FStar.OrdSetProps.fold@tok @u0))
    :qid function_token_typing_FStar.OrdSetProps.fold))
  :named function_token_typing_FStar.OrdSetProps.fold))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x1 @x2 @u0))
      (HasType @x5 (FStar.OrdSet.ordset @x1 @x3))
      (HasType @x6 (Tm_refine_a1f84a1be87b5467c3205d3ef94f9f67 @u0 @x1 @x3 @x5 @x2)))
     (HasType (FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.OrdSetProps.fold))
  :named typing_FStar.OrdSetProps.fold))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq (FStar.OrdSet.ordset a f) /\
; (forall (return_val: Prims.eqtype).
;     return_val == FStar.OrdSet.ordset a f ==>
;     (forall (any_result: Prims.bool).
;         s = FStar.OrdSet.empty == any_result ==>
;         (forall (k: Prims.pure_post b).
;             (forall (x: b). {:pattern Prims.guard_free (k x)} k x) ==>
;             ~(s = FStar.OrdSet.empty = true) ==>
;             (forall (b: Prims.bool).
;                 s = FStar.OrdSet.empty == b ==>
;                 (forall (b: FStar.Pervasives.Native.option a).
;                     FStar.OrdSet.choose s == b ==>
;                     (~(Some? b) ==> Prims.l_False) /\
;                     (forall (b: a).
;                         b == FStar.Pervasives.Native.Some b ==>
;                         FStar.OrdSet.size (FStar.OrdSet.remove b s) << FStar.OrdSet.size s))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fold’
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
   ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSetProps.fst(23,2-27,14)
   (and
    ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(23,9-23,14)
    (or
     label_1
     ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(23,9-23,14)
     (Valid
      ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(23,9-23,14)
      (Prims.hasEq
       U_zero
       (FStar.OrdSet.ordset
        x_9cd1733a5204f989dbb2f01d5984df93_1
        x_c5c25dca247d508510a7affacd974ee2_3))))
    ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSetProps.fst(23,2-27,14)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 Prims.eqtype)
        ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSetProps.fst(23,2-27,14)
        (=
         @x0
         (FStar.OrdSet.ordset
          x_9cd1733a5204f989dbb2f01d5984df93_1
          x_c5c25dca247d508510a7affacd974ee2_3)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSetProps.fst(23,2-27,14)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.bool)
           ;; def=FStar.OrdSetProps.fst(23,5-23,14); use=FStar.OrdSetProps.fst(23,5-23,14)
           (=
            (Prims.op_Equality
             (FStar.OrdSet.ordset
              x_9cd1733a5204f989dbb2f01d5984df93_1
              x_c5c25dca247d508510a7affacd974ee2_3)
             x_34dc71006f0a069879a6d574d22d2a15_5
             (FStar.OrdSet.empty
              x_9cd1733a5204f989dbb2f01d5984df93_1
              x_c5c25dca247d508510a7affacd974ee2_3))
            @x1))
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (Prims.pure_post uu___271 x_b649f74a9eb3f9f760a2a847da1ad839_2))
              ;; def=Prims.fst(368,29-368,90); use=FStar.OrdSetProps.fst(23,2-27,14)
              (forall ((@x3 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSetProps.fst(23,2-27,14)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSetProps.fst(23,2-27,14)
                 (ApplyTT @x2 @x3))
                :pattern ((ApplyTT @x2 @x3))
                :qid @query.3))
              ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSetProps.fst(23,2-27,14)
              (not
               ;; def=FStar.OrdSetProps.fst(23,5-23,14); use=FStar.OrdSetProps.fst(23,5-23,14)
               (=
                (Prims.op_Equality
                 (FStar.OrdSet.ordset
                  x_9cd1733a5204f989dbb2f01d5984df93_1
                  x_c5c25dca247d508510a7affacd974ee2_3)
                 x_34dc71006f0a069879a6d574d22d2a15_5
                 (FStar.OrdSet.empty
                  x_9cd1733a5204f989dbb2f01d5984df93_1
                  x_c5c25dca247d508510a7affacd974ee2_3))
                (BoxBool true))))
             ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSetProps.fst(23,2-27,14)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.bool)
                 ;; def=FStar.OrdSetProps.fst(23,5-27,14); use=FStar.OrdSetProps.fst(23,5-27,14)
                 (=
                  (Prims.op_Equality
                   (FStar.OrdSet.ordset
                    x_9cd1733a5204f989dbb2f01d5984df93_1
                    x_c5c25dca247d508510a7affacd974ee2_3)
                   x_34dc71006f0a069879a6d574d22d2a15_5
                   (FStar.OrdSet.empty
                    x_9cd1733a5204f989dbb2f01d5984df93_1
                    x_c5c25dca247d508510a7affacd974ee2_3))
                  @x3))
                ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSetProps.fst(23,2-27,14)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType
                     @x4
                     (FStar.Pervasives.Native.option U_zero x_9cd1733a5204f989dbb2f01d5984df93_1))
                    ;; def=FStar.OrdSetProps.fst(25,8-25,25); use=FStar.OrdSetProps.fst(25,8-25,25)
                    (=
                     (FStar.OrdSet.choose
                      x_9cd1733a5204f989dbb2f01d5984df93_1
                      x_c5c25dca247d508510a7affacd974ee2_3
                      x_34dc71006f0a069879a6d574d22d2a15_5)
                     @x4))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSetProps.fst(23,2-27,14)
                   (and
                    (implies
                     ;; def=FStar.OrdSetProps.fst(25,8-25,14); use=FStar.OrdSetProps.fst(25,8-25,14)
                     (not
                      ;; def=FStar.OrdSetProps.fst(25,8-25,14); use=FStar.OrdSetProps.fst(25,8-25,14)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_Some
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_1
                        @x4)))
                     label_2)
                    ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSetProps.fst(23,2-27,14)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 x_9cd1733a5204f989dbb2f01d5984df93_1)
                        ;; def=FStar.OrdSetProps.fst(25,8-25,14); use=FStar.OrdSetProps.fst(25,8-25,14)
                        (=
                         @x4
                         (FStar.Pervasives.Native.Some
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_1
                          @x5)))
                       ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(26,37-26,38)
                       (or
                        label_3
                        ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(26,37-26,38)
                        (Valid
                         ;; def=FStar.OrdSetProps.fst(23,2-27,14); use=FStar.OrdSetProps.fst(26,37-26,38)
                         (Prims.precedes
                          U_zero
                          U_zero
                          Prims.nat
                          Prims.nat
                          (FStar.OrdSet.size
                           x_9cd1733a5204f989dbb2f01d5984df93_1
                           x_c5c25dca247d508510a7affacd974ee2_3
                           (FStar.OrdSet.remove
                            x_9cd1733a5204f989dbb2f01d5984df93_1
                            x_c5c25dca247d508510a7affacd974ee2_3
                            @x5
                            x_34dc71006f0a069879a6d574d22d2a15_5))
                          (FStar.OrdSet.size
                           x_9cd1733a5204f989dbb2f01d5984df93_1
                           x_c5c25dca247d508510a7affacd974ee2_3
                           x_34dc71006f0a069879a6d574d22d2a15_5)))))
                      :qid @query.6))))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.2)))
         :qid @query.1)))
      :qid @query))))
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

; QUERY ID: (FStar.OrdSetProps.fold, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSetProps.fold (Universe Term Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.OrdSetProps.fold.fuel_instrumented
 (Fuel Universe Term Term Term Term Term Term)
 Term)
(declare-fun FStar.OrdSetProps.insert (Term Term Term Term) Term)
(declare-fun FStar.OrdSetProps.union_ (Term Term Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_a7d27e897e994aa5b3ca57d970474854 (Term Term) Term)
; e: a -> s: ordset a f -> ordset a f
(declare-fun Tm_arrow_25f7aba22cf04446516082d904edbddb (Term Term) Term)
; _: a -> _: b -> b
(declare-fun Tm_arrow_a5c9964335f3e81032d69ad567373b78 (Term Term Universe) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.OrdSetProps.fold; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.OrdSetProps.fold.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_correspondence_FStar.OrdSetProps.fold.fuel_instrumented))
  :named @fuel_correspondence_FStar.OrdSetProps.fold.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.OrdSetProps.fold; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.OrdSetProps.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (FStar.OrdSetProps.fold.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :pattern ((FStar.OrdSetProps.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_irrelevance_FStar.OrdSetProps.fold.fuel_instrumented))
  :named @fuel_irrelevance_FStar.OrdSetProps.fold.fuel_instrumented))
; interpretation_Tm_arrow_25f7aba22cf04446516082d904edbddb
;;; Fact-ids: Name FStar.OrdSetProps.union'; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(34,13-34,59); use=FStar.OrdSetProps.fst(34,34-34,59)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_25f7aba22cf04446516082d904edbddb @x1 @x2))
     (and
      ;; def=FStar.OrdSetProps.fst(34,13-34,59); use=FStar.OrdSetProps.fst(34,34-34,59)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 (FStar.OrdSet.ordset @x1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) (FStar.OrdSet.ordset @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_25f7aba22cf04446516082d904edbddb.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSetProps.fst(34,13-34,59); use=FStar.OrdSetProps.fst(34,34-34,59)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_25f7aba22cf04446516082d904edbddb.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_25f7aba22cf04446516082d904edbddb @x1 @x2)))
    :qid FStar.OrdSetProps_interpretation_Tm_arrow_25f7aba22cf04446516082d904edbddb))
  :named FStar.OrdSetProps_interpretation_Tm_arrow_25f7aba22cf04446516082d904edbddb))
; interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78
;;; Fact-ids: Name FStar.OrdSetProps.fold; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x1 @x2 @u3))
     (and
      ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x1 @x2 @u3)))
    :qid FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
  :named FStar.OrdSetProps_interpretation_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.OrdSetProps.insert
;;; Fact-ids: Name FStar.OrdSetProps.insert; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(31,4-31,10); use=FStar.OrdSetProps.fst(31,4-31,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSetProps.insert @x0 @x1 @x2 @x3)
     (FStar.OrdSet.union @x0 @x1 (FStar.OrdSet.singleton @x0 @x1 @x2) @x3))
    :pattern ((FStar.OrdSetProps.insert @x0 @x1 @x2 @x3))
    :qid equation_FStar.OrdSetProps.insert))
  :named equation_FStar.OrdSetProps.insert))
; Equation for FStar.OrdSetProps.union'
;;; Fact-ids: Name FStar.OrdSetProps.union'; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(34,4-34,10); use=FStar.OrdSetProps.fst(34,4-34,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3)
     (FStar.OrdSetProps.fold
      U_zero
      @x0
      (FStar.OrdSet.ordset @x0 @x1)
      @x1
      (Tm_abs_a7d27e897e994aa5b3ca57d970474854 @x0 @x1)
      @x2
      @x3))
    :pattern ((FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3))
    :qid equation_FStar.OrdSetProps.union_))
  :named equation_FStar.OrdSetProps.union_))
; Equation for fuel-instrumented recursive function: FStar.OrdSetProps.fold
;;; Fact-ids: Name FStar.OrdSetProps.fold; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.OrdSet.cmp @x2))
      (HasType @x5 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x2 @x3 @u1))
      (HasType @x6 (FStar.OrdSet.ordset @x2 @x4))
      (HasType @x7 @x3))
     (=
      (FStar.OrdSetProps.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (let
        ((@lb8 (Prims.op_Equality (FStar.OrdSet.ordset @x2 @x4) @x6 (FStar.OrdSet.empty @x2 @x4))))
       (ite
        (= @lb8 (BoxBool true))
        @x7
        (let ((@lb9 (FStar.OrdSet.choose @x2 @x4 @x6)))
         (ite
          (is-FStar.Pervasives.Native.Some @lb9)
          (ApplyTT
           (ApplyTT @x5 (FStar.Pervasives.Native.Some_@v @lb9))
           (FStar.OrdSetProps.fold.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            @x4
            @x5
            (FStar.OrdSet.remove @x2 @x4 (FStar.Pervasives.Native.Some_@v @lb9) @x6)
            @x7))
          Tm_unit))))))
    :weight 0
    :pattern ((FStar.OrdSetProps.fold.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_with_fuel_FStar.OrdSetProps.fold.fuel_instrumented))
  :named equation_with_fuel_FStar.OrdSetProps.fold.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; interpretation_Tm_abs_a7d27e897e994aa5b3ca57d970474854
;;; Fact-ids: Name FStar.OrdSetProps.union'; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(34,64-34,74); use=FStar.OrdSetProps.fst(34,64-34,74)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_a7d27e897e994aa5b3ca57d970474854 @x2 @x3) @x0) @x1)
     (FStar.OrdSetProps.insert @x2 @x3 @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_a7d27e897e994aa5b3ca57d970474854 @x2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_a7d27e897e994aa5b3ca57d970474854))
  :named interpretation_Tm_abs_a7d27e897e994aa5b3ca57d970474854))
; kinding_Tm_arrow_25f7aba22cf04446516082d904edbddb
;;; Fact-ids: Name FStar.OrdSetProps.union'; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(34,13-34,59); use=FStar.OrdSetProps.fst(34,34-34,59)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_25f7aba22cf04446516082d904edbddb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_25f7aba22cf04446516082d904edbddb @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_25f7aba22cf04446516082d904edbddb))
  :named kinding_Tm_arrow_25f7aba22cf04446516082d904edbddb))
; kinding_Tm_arrow_a5c9964335f3e81032d69ad567373b78
;;; Fact-ids: Name FStar.OrdSetProps.fold; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,15-22,28); use=FStar.OrdSetProps.fst(22,15-22,28)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
  :named kinding_Tm_arrow_a5c9964335f3e81032d69ad567373b78))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.OrdSetProps.fold; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 Prims.eqtype)
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.OrdSet.cmp @x2))
      (HasType @x5 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x2 @x3 @u1))
      (HasType @x6 (FStar.OrdSet.ordset @x2 @x4))
      (HasType @x7 @x3))
     (HasType (FStar.OrdSetProps.fold.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7) @x3))
    :pattern ((FStar.OrdSetProps.fold.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.OrdSetProps.fold.fuel_instrumented))
  :named token_correspondence_FStar.OrdSetProps.fold.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.OrdSetProps.fold; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(22,8-22,12); use=FStar.OrdSetProps.fst(22,8-22,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (Tm_arrow_a5c9964335f3e81032d69ad567373b78 @x1 @x2 @u0))
      (HasType @x5 (FStar.OrdSet.ordset @x1 @x3))
      (HasType @x6 @x2))
     (HasType (FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.OrdSetProps.fold @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.OrdSetProps.fold))
  :named typing_FStar.OrdSetProps.fold))
; free var typing
;;; Fact-ids: Name FStar.OrdSetProps.insert; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(31,4-31,10); use=FStar.OrdSetProps.fst(31,4-31,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSetProps.insert @x0 @x1 @x2 @x3) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSetProps.insert @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSetProps.insert))
  :named typing_FStar.OrdSetProps.insert))
; free var typing
;;; Fact-ids: Name FStar.OrdSetProps.union'; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(34,4-34,10); use=FStar.OrdSetProps.fst(34,4-34,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSetProps.union_))
  :named typing_FStar.OrdSetProps.union_))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_a7d27e897e994aa5b3ca57d970474854
;;; Fact-ids: Name FStar.OrdSetProps.union'; Namespace FStar.OrdSetProps
(assert
 (! ;; def=FStar.OrdSetProps.fst(34,64-34,74); use=FStar.OrdSetProps.fst(34,64-34,74)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_a7d27e897e994aa5b3ca57d970474854 @x0 @x1)
     (Tm_arrow_25f7aba22cf04446516082d904edbddb @x0 @x1))
    :pattern ((Tm_abs_a7d27e897e994aa5b3ca57d970474854 @x0 @x1))
    :qid typing_Tm_abs_a7d27e897e994aa5b3ca57d970474854))
  :named typing_Tm_abs_a7d27e897e994aa5b3ca57d970474854))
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
; s1 : FStar.OrdSet.ordset a f (FStar.OrdSet.ordset a f)
(declare-fun x_3963c708585e84be8cb36ae94c32dace_2 () Term)
; binder_x_3963c708585e84be8cb36ae94c32dace_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_3963c708585e84be8cb36ae94c32dace_2
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))
  :named binder_x_3963c708585e84be8cb36ae94c32dace_2))
; s2 : FStar.OrdSet.ordset a f (FStar.OrdSet.ordset a f)
(declare-fun x_3963c708585e84be8cb36ae94c32dace_3 () Term)
; binder_x_3963c708585e84be8cb36ae94c32dace_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_3963c708585e84be8cb36ae94c32dace_3
   (FStar.OrdSet.ordset x_9cd1733a5204f989dbb2f01d5984df93_0 x_8ef5587a6264fd81b0d3cac747e5a773_1))
  :named binder_x_3963c708585e84be8cb36ae94c32dace_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.OrdSetProps.union_lemma (Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.OrdSetProps.union_lemma@tok () Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdSetProps.fst(43,31-43,32)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.option U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdSetProps.fst(43,31-43,32)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d))
    :qid refinement_interpretation_Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d))
  :named refinement_interpretation_Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d))
; haseq for Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d))
   (Valid
    (Prims.hasEq U_zero (FStar.Pervasives.Native.option U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_ea1bff8a1c158d6ce7034ac19de09a5d))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (forall (x: a).
;           FStar.OrdSet.mem x (FStar.OrdSet.union s1 s2) =
;           FStar.OrdSet.mem x (FStar.OrdSetProps.union' s1 s2)) ==>
;       p pure_result) ==>
;   Prims.hasEq (FStar.OrdSet.ordset a f) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.OrdSet.ordset a f ==>
;       (forall (any_result: Prims.bool).
;           s1 = FStar.OrdSet.empty == any_result ==>
;           (forall (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (s1 = FStar.OrdSet.empty == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;               (~(s1 = FStar.OrdSet.empty = true) ==>
;                 (forall (b: Prims.bool).
;                     s1 = FStar.OrdSet.empty == b ==>
;                     Some? (FStar.OrdSet.choose s1) /\
;                     (forall (return_val: _: FStar.Pervasives.Native.option a {Some? _}).
;                         return_val == FStar.OrdSet.choose s1 ==>
;                         (forall (any_result: a).
;                             (FStar.OrdSet.choose s1).v == any_result ==>
;                             (forall (any_result: FStar.OrdSet.ordset a f).
;                                 FStar.OrdSet.remove (FStar.OrdSet.choose s1).v s1 == any_result ==>
;                                 FStar.OrdSet.size (FStar.OrdSet.remove (FStar.OrdSet.choose s1).v s1
;                                   ) <<
;                                 FStar.OrdSet.size s1 /\
;                                 (forall (any_result: FStar.OrdSet.ordset a f).
;                                     s2 == any_result ==>
;                                     (forall (pure_result: Prims.unit).
;                                         (forall (x: a).
;                                             FStar.OrdSet.mem x
;                                               (FStar.OrdSet.union (FStar.OrdSet.remove (FStar.OrdSet.choose
;                                                           s1)
;                                                         .v
;                                                       s1)
;                                                   s2) =
;                                             FStar.OrdSet.mem x
;                                               (FStar.OrdSetProps.union' (FStar.OrdSet.remove (FStar.OrdSet.choose
;                                                           s1)
;                                                         .v
;                                                       s1)
;                                                   s2)) ==>
;                                         k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec union_lemma’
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
   ;; def=FStar.OrdSetProps.fst(41,2-43,52); use=FStar.OrdSetProps.fst(41,2-43,52)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSetProps.fst(41,2-43,52)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.OrdSetProps.fst(38,29-38,83); use=FStar.OrdSetProps.fst(41,2-43,52)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
              ;; def=FStar.OrdSetProps.fst(38,40-38,82); use=FStar.OrdSetProps.fst(41,2-43,52)
              (or
               label_2
               ;; def=FStar.OrdSetProps.fst(38,40-38,82); use=FStar.OrdSetProps.fst(41,2-43,52)
               (=
                (FStar.OrdSet.mem
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                 @x2
                 (FStar.OrdSet.union
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  x_3963c708585e84be8cb36ae94c32dace_2
                  x_3963c708585e84be8cb36ae94c32dace_3))
                (FStar.OrdSet.mem
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1
                 @x2
                 (FStar.OrdSetProps.union_
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                  x_3963c708585e84be8cb36ae94c32dace_2
                  x_3963c708585e84be8cb36ae94c32dace_3)))))
             :qid @query.2)))
          ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(41,2-43,52)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(41,2-43,52)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(41,2-43,52)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(41,2-43,52)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSetProps.fst(41,2-43,52)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(41,10-41,15)
       (or
        label_3
        ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(41,10-41,15)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(41,10-41,15)
         (Prims.hasEq
          U_zero
          (FStar.OrdSet.ordset
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_8ef5587a6264fd81b0d3cac747e5a773_1))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSetProps.fst(41,2-43,52)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSetProps.fst(41,2-43,52)
           (=
            @x1
            (FStar.OrdSet.ordset
             x_9cd1733a5204f989dbb2f01d5984df93_0
             x_8ef5587a6264fd81b0d3cac747e5a773_1)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSetProps.fst(41,2-43,52)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.bool)
              ;; def=FStar.OrdSetProps.fst(41,5-41,15); use=FStar.OrdSetProps.fst(41,5-41,15)
              (=
               (Prims.op_Equality
                (FStar.OrdSet.ordset
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1)
                x_3963c708585e84be8cb36ae94c32dace_2
                (FStar.OrdSet.empty
                 x_9cd1733a5204f989dbb2f01d5984df93_0
                 x_8ef5587a6264fd81b0d3cac747e5a773_1))
               @x2))
             ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSetProps.fst(41,2-43,52)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(368,4-368,99); use=FStar.OrdSetProps.fst(41,2-43,52)
                 (forall ((@x4 Term))
                  (! (implies
                    ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSetProps.fst(41,2-43,52)
                    (Valid
                     ;; def=Prims.fst(368,75-368,81); use=FStar.OrdSetProps.fst(41,2-43,52)
                     (ApplyTT @x0 @x4))
                    ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSetProps.fst(41,2-43,52)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.OrdSetProps.fst(41,2-43,52)
                     (ApplyTT @x3 @x4)))
                   :weight 0
                   :pattern ((ApplyTT @x3 @x4))
                   :qid @query.6)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.OrdSetProps.fst(41,2-43,52)
                (and
                 (implies
                  ;; def=FStar.OrdSetProps.fst(41,5-41,15); use=FStar.OrdSetProps.fst(41,5-41,15)
                  (=
                   (Prims.op_Equality
                    (FStar.OrdSet.ordset
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1)
                    x_3963c708585e84be8cb36ae94c32dace_2
                    (FStar.OrdSet.empty
                     x_9cd1733a5204f989dbb2f01d5984df93_0
                     x_8ef5587a6264fd81b0d3cac747e5a773_1))
                   (BoxBool true))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSetProps.fst(41,2-43,52)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 Prims.unit)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSetProps.fst(41,2-43,52)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.OrdSetProps.fst(41,2-43,52)
                      (ApplyTT @x3 @x4)))
                    :qid @query.7)))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.OrdSetProps.fst(41,2-43,52)
                  (not
                   ;; def=FStar.OrdSetProps.fst(41,5-41,15); use=FStar.OrdSetProps.fst(41,5-41,15)
                   (=
                    (Prims.op_Equality
                     (FStar.OrdSet.ordset
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1)
                     x_3963c708585e84be8cb36ae94c32dace_2
                     (FStar.OrdSet.empty
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_8ef5587a6264fd81b0d3cac747e5a773_1))
                    (BoxBool true)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.OrdSetProps.fst(41,2-43,52)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 Prims.bool)
                      ;; def=FStar.OrdSetProps.fst(41,5-43,52); use=FStar.OrdSetProps.fst(41,5-43,52)
                      (=
                       (Prims.op_Equality
                        (FStar.OrdSet.ordset
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1)
                        x_3963c708585e84be8cb36ae94c32dace_2
                        (FStar.OrdSet.empty
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_8ef5587a6264fd81b0d3cac747e5a773_1))
                       @x4))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSetProps.fst(41,2-43,52)
                     (and
                      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdSetProps.fst(43,33-43,44)
                      (or
                       label_4
                       ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdSetProps.fst(43,33-43,44)
                       (BoxBool_proj_0
                        (FStar.Pervasives.Native.uu___is_Some
                         U_zero
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         (FStar.OrdSet.choose
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_8ef5587a6264fd81b0d3cac747e5a773_1
                          x_3963c708585e84be8cb36ae94c32dace_2))))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.OrdSetProps.fst(41,2-43,52)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Tm_refine_ea1bff8a1c158d6ce7034ac19de09a5d)
                          ;; def=Prims.fst(322,26-322,41); use=FStar.OrdSetProps.fst(41,2-43,52)
                          (=
                           @x5
                           (FStar.OrdSet.choose
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                            x_3963c708585e84be8cb36ae94c32dace_2)))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSetProps.fst(41,2-43,52)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                             ;; def=FStar.OrdSetProps.fst(41,2-43,52); use=FStar.OrdSetProps.fst(41,2-43,52)
                             (=
                              (FStar.Pervasives.Native.__proj__Some__item__v
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               (FStar.OrdSet.choose
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                x_3963c708585e84be8cb36ae94c32dace_2))
                              @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSetProps.fst(41,2-43,52)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (FStar.OrdSet.ordset
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1))
                                ;; def=FStar.OrdSetProps.fst(36,42-43,49); use=FStar.OrdSetProps.fst(41,2-43,52)
                                (=
                                 (FStar.OrdSet.remove
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_8ef5587a6264fd81b0d3cac747e5a773_1
                                  (FStar.Pervasives.Native.__proj__Some__item__v
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   (FStar.OrdSet.choose
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    x_3963c708585e84be8cb36ae94c32dace_2))
                                  x_3963c708585e84be8cb36ae94c32dace_2)
                                 @x7))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.OrdSetProps.fst(41,2-43,52)
                               (and
                                ;; def=FStar.OrdSetProps.fst(41,2-43,52); use=FStar.OrdSetProps.fst(43,50-43,52)
                                (or
                                 label_5
                                 ;; def=FStar.OrdSetProps.fst(41,2-43,52); use=FStar.OrdSetProps.fst(43,50-43,52)
                                 (Valid
                                  ;; def=FStar.OrdSetProps.fst(41,2-43,52); use=FStar.OrdSetProps.fst(43,50-43,52)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   Prims.nat
                                   Prims.nat
                                   (FStar.OrdSet.size
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    (FStar.OrdSet.remove
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_8ef5587a6264fd81b0d3cac747e5a773_1
                                     (FStar.Pervasives.Native.__proj__Some__item__v
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      (FStar.OrdSet.choose
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_8ef5587a6264fd81b0d3cac747e5a773_1
                                       x_3963c708585e84be8cb36ae94c32dace_2))
                                     x_3963c708585e84be8cb36ae94c32dace_2))
                                   (FStar.OrdSet.size
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_8ef5587a6264fd81b0d3cac747e5a773_1
                                    x_3963c708585e84be8cb36ae94c32dace_2))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.OrdSetProps.fst(41,2-43,52)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (FStar.OrdSet.ordset
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_8ef5587a6264fd81b0d3cac747e5a773_1))
                                    ;; def=FStar.OrdSetProps.fst(36,59-40,40); use=FStar.OrdSetProps.fst(41,2-43,52)
                                    (= x_3963c708585e84be8cb36ae94c32dace_3 @x8))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSetProps.fst(43,4-43,15)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Prims.unit)
                                       ;; def=FStar.OrdSetProps.fst(38,29-38,83); use=FStar.OrdSetProps.fst(43,4-43,15)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (HasType @x10 x_9cd1733a5204f989dbb2f01d5984df93_0)
                                          ;; def=FStar.OrdSetProps.fst(38,40-38,82); use=FStar.OrdSetProps.fst(43,4-43,15)
                                          (=
                                           (FStar.OrdSet.mem
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                                            @x10
                                            (FStar.OrdSet.union
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             x_8ef5587a6264fd81b0d3cac747e5a773_1
                                             (FStar.OrdSet.remove
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                                              (FStar.Pervasives.Native.__proj__Some__item__v
                                               U_zero
                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                               (FStar.OrdSet.choose
                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                x_3963c708585e84be8cb36ae94c32dace_2))
                                              x_3963c708585e84be8cb36ae94c32dace_2)
                                             x_3963c708585e84be8cb36ae94c32dace_3))
                                           (FStar.OrdSet.mem
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            x_8ef5587a6264fd81b0d3cac747e5a773_1
                                            @x10
                                            (FStar.OrdSetProps.union_
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             x_8ef5587a6264fd81b0d3cac747e5a773_1
                                             (FStar.OrdSet.remove
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_8ef5587a6264fd81b0d3cac747e5a773_1
                                              (FStar.Pervasives.Native.__proj__Some__item__v
                                               U_zero
                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                               (FStar.OrdSet.choose
                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                x_8ef5587a6264fd81b0d3cac747e5a773_1
                                                x_3963c708585e84be8cb36ae94c32dace_2))
                                              x_3963c708585e84be8cb36ae94c32dace_2)
                                             x_3963c708585e84be8cb36ae94c32dace_3))))
                                         :qid @query.14)))
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(43,4-43,15)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(43,4-43,15)
                                       (ApplyTT @x3 @x9)))
                                     :qid @query.13)))
                                  :qid @query.12))))
                              :qid @query.11)))
                           :qid @query.10)))
                        :qid @query.9))))
                    :qid @query.8)))))
               :qid @query.5)))
            :qid @query.4)))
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

; QUERY ID: (FStar.OrdSetProps.union_lemma, 1)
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
 (! ;; def=FStar.OrdSetProps.fst(46,37-46,43); use=FStar.OrdSetProps.fst(46,21-46,26)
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
; While typechecking the top-level declaration ‘val FStar.OrdSetProps.union_lemma'’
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
   ;; def=FStar.OrdSetProps.fst(45,0-47,59); use=FStar.OrdSetProps.fst(45,0-47,59)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.OrdSet.cmp @x0))
       (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(47,31-47,36)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(47,31-47,36)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.OrdSetProps.fst(47,31-47,36)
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

; QUERY ID: (FStar.OrdSetProps.union_lemma', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.equal (Term Term Term Term) Term)
(declare-fun Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 (Term Term Term Term) Term)
; Equation for FStar.OrdSet.equal
;;; Fact-ids: Name FStar.OrdSet.equal; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(92,4-92,9); use=FStar.OrdSet.fsti(92,4-92,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdSet.equal @x0 @x1 @x2 @x3)
     (Prims.l_Forall U_zero @x0 (Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 @x0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdSet.equal @x0 @x1 @x2 @x3))
    :qid defn_equation_FStar.OrdSet.equal))
  :named defn_equation_FStar.OrdSet.equal))
; Equation for FStar.OrdSet.equal
;;; Fact-ids: Name FStar.OrdSet.equal; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(92,4-92,9); use=FStar.OrdSet.fsti(92,4-92,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.OrdSet.equal @x0 @x1 @x2 @x3))
     ;; def=FStar.OrdSet.fsti(93,2-93,43); use=FStar.OrdSet.fsti(93,2-93,43)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x0)
        ;; def=FStar.OrdSet.fsti(93,12-93,43); use=FStar.OrdSet.fsti(93,12-93,43)
        (= (FStar.OrdSet.mem @x0 @x1 @x4 @x2) (FStar.OrdSet.mem @x0 @x1 @x4 @x3)))
       :qid equation_FStar.OrdSet.equal.1)))
    :pattern ((FStar.OrdSet.equal @x0 @x1 @x2 @x3))
    :qid equation_FStar.OrdSet.equal))
  :named equation_FStar.OrdSet.equal))
; interpretation_Tm_abs_60f5c91078c4feb4e5467f91f93db1f9
;;; Fact-ids: Name FStar.OrdSet.equal; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(93,2-93,43); use=FStar.OrdSet.fsti(93,2-93,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 @x1 @x2 @x3 @x4) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.bool
       (FStar.OrdSet.mem @x1 @x2 @x0 @x3)
       (FStar.OrdSet.mem @x1 @x2 @x0 @x4))))
    :pattern ((ApplyTT (Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_60f5c91078c4feb4e5467f91f93db1f9))
  :named interpretation_Tm_abs_60f5c91078c4feb4e5467f91f93db1f9))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.OrdSet.equal; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(93,2-93,43); use=FStar.OrdSet.fsti(93,2-93,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 @x0 @x1 @x2 @x3)))
     ;; def=FStar.OrdSet.fsti(93,2-93,43); use=FStar.OrdSet.fsti(93,2-93,43)
     (forall ((@x4 Term))
      (! (implies
        (HasType @x4 @x0)
        ;; def=FStar.OrdSet.fsti(93,12-93,43); use=FStar.OrdSet.fsti(93,12-93,43)
        (= (FStar.OrdSet.mem @x0 @x1 @x4 @x2) (FStar.OrdSet.mem @x0 @x1 @x4 @x3)))
       :qid l_quant_interp_305f014fbdb2e53fb760da2b6e445007.1)))
    :pattern
     ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 @x0 @x1 @x2 @x3))))
    :qid l_quant_interp_305f014fbdb2e53fb760da2b6e445007))
  :named l_quant_interp_305f014fbdb2e53fb760da2b6e445007))
; Lemma: FStar.OrdSet.eq_lemma
;;; Fact-ids: Name FStar.OrdSet.eq_lemma; Namespace FStar.OrdSet
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1))
      ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdSet.fsti(96,33-96,46)
      (Valid
       ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdSet.fsti(96,33-96,46)
       (FStar.OrdSet.equal @x0 @x1 @x2 @x3)))
     ;; def=FStar.OrdSet.fsti(97,32-97,41); use=FStar.OrdSet.fsti(97,32-97,41)
     (= @x2 @x3))
    :pattern ((FStar.OrdSet.equal @x0 @x1 @x2 @x3))
    :qid lemma_FStar.OrdSet.eq_lemma))
  :named lemma_FStar.OrdSet.eq_lemma))
; free var typing
;;; Fact-ids: Name FStar.OrdSet.equal; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(92,4-92,9); use=FStar.OrdSet.fsti(92,4-92,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 (FStar.OrdSet.ordset @x0 @x1))
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdSet.equal @x0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.OrdSet.equal @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdSet.equal))
  :named typing_FStar.OrdSet.equal))
; typing_Tm_abs_60f5c91078c4feb4e5467f91f93db1f9
;;; Fact-ids: Name FStar.OrdSet.equal; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(93,2-93,43); use=FStar.OrdSet.fsti(93,2-93,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 @x0 @x1 @x2 @x3)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_60f5c91078c4feb4e5467f91f93db1f9 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_60f5c91078c4feb4e5467f91f93db1f9))
  :named typing_Tm_abs_60f5c91078c4feb4e5467f91f93db1f9))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.OrdSet.cmp a)
;   (s1: FStar.OrdSet.ordset a f)
;   (s2: FStar.OrdSet.ordset a f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdSet.union s1 s2 = FStar.OrdSetProps.union' s1 s2 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (forall (x: a).
;             FStar.OrdSet.mem x (FStar.OrdSet.union s1 s2) =
;             FStar.OrdSet.mem x (FStar.OrdSetProps.union' s1 s2)) ==>
;         FStar.OrdSet.equal (FStar.OrdSet.union s1 s2) (FStar.OrdSetProps.union' s1 s2) /\
;         (forall (pure_result: Prims.unit).
;             FStar.OrdSet.union s1 s2 = FStar.OrdSetProps.union' s1 s2 ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let union_lemma'’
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
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSetProps.fst(49,2-50,39)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.OrdSetProps.fst(47,30-47,58); use=FStar.OrdSetProps.fst(49,2-50,39)
              (or
               label_2
               ;; def=FStar.OrdSetProps.fst(47,30-47,58); use=FStar.OrdSetProps.fst(49,2-50,39)
               (= (FStar.OrdSet.union @x0 @x1 @x2 @x3) (FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(49,2-50,39)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(49,2-50,39)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(49,2-50,39)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(49,2-50,39)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSetProps.fst(49,2-49,13)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.OrdSetProps.fst(38,29-38,83); use=FStar.OrdSetProps.fst(49,2-49,13)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 @x0)
                ;; def=FStar.OrdSetProps.fst(38,40-38,82); use=FStar.OrdSetProps.fst(49,2-49,13)
                (=
                 (FStar.OrdSet.mem @x0 @x1 @x6 (FStar.OrdSet.union @x0 @x1 @x2 @x3))
                 (FStar.OrdSet.mem @x0 @x1 @x6 (FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3))))
               :qid @query.4)))
            ;; def=Prims.fst(409,29-409,97); use=FStar.OrdSetProps.fst(50,2-50,10)
            (and
             ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdSetProps.fst(50,2-50,10)
             (or
              label_3
              ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdSetProps.fst(50,2-50,10)
              (Valid
               ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdSetProps.fst(50,2-50,10)
               (FStar.OrdSet.equal
                @x0
                @x1
                (FStar.OrdSet.union @x0 @x1 @x2 @x3)
                (FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3))))
             ;; def=Prims.fst(409,36-409,97); use=FStar.OrdSetProps.fst(50,2-50,10)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.unit)
                 ;; def=FStar.OrdSet.fsti(97,32-97,41); use=FStar.OrdSetProps.fst(50,2-50,10)
                 (= (FStar.OrdSet.union @x0 @x1 @x2 @x3) (FStar.OrdSetProps.union_ @x0 @x1 @x2 @x3)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(50,2-50,10)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.OrdSetProps.fst(50,2-50,10)
                 (ApplyTT @x4 @x6)))
               :qid @query.5))))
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

; QUERY ID: (FStar.OrdSetProps.union_lemma', 2)
; STATUS: unsat
