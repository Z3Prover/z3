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
(declare-fun FStar.OrdSet.cmp (Term) Term)
(declare-fun FStar.OrdSet.empty (Term Term) Term)
(declare-fun FStar.OrdSet.mem (Term Term Term Term) Term)
(declare-fun FStar.OrdSet.ordset (Term Term) Term)
(declare-fun FStar.OrdSet.total_order (Term Term) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 (Term Term Term Term) Term)
(declare-fun Tm_abs_2c9b638708af026ae072d3cfbb609207 (Term Universe Term) Term)
(declare-fun Tm_abs_41df18bdc27f65559c03246730a77806 (Term Term Term) Term)
(declare-fun Tm_abs_4b5586a34da8b9ef20c686ffb0674ba9 (Term Term Term) Term)
(declare-fun Tm_abs_5095a085bf07aa102711fdc794a10d40 (Term Term) Term)
(declare-fun Tm_abs_86c2232049ba98db42e8f6d360efe23f (Term Term) Term)
(declare-fun Tm_abs_899358da1b845bf0f36f70489dce0c1b (Term Term Term) Term)
(declare-fun Tm_abs_a75cec2915107c0935a4203c94bd84c7 (Term Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_af7e63f215cb18ff2dbd0c63a5bf9857 (Term Term) Term)
; x: a -> b x
(declare-fun Tm_arrow_505f8adb466dc430d209c7de298af914 (Term Term Universe Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; _: k -> Type
(declare-fun Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b (Term Universe) Term)
; x: a -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a94de11175d00fdbbdf07b37c09f231c (Universe Universe Term Term) Term)
(declare-fun Tm_refine_ab7002f28034b3367f374997a0b53d50 (Term) Term)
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
; interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(22,11-22,12); use=FStar.OrdMap.fst(23,6-23,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2))
     (and
      ;; def=FStar.OrdMap.fst(22,11-22,12); use=FStar.OrdMap.fst(23,6-23,20)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) (Tm_type @u2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.OrdMap_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x1 @u2)))
    :qid FStar.OrdMap_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named FStar.OrdMap_interpretation_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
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
; interpretation_Tm_abs_2c9b638708af026ae072d3cfbb609207
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(23,31-23,39); use=FStar.OrdMap.fst(23,31-23,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x1 @u2 @x3) @x0)
     (FStar.Pervasives.Native.option @u2 @x3))
    :pattern ((ApplyTT (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2c9b638708af026ae072d3cfbb609207))
  :named interpretation_Tm_abs_2c9b638708af026ae072d3cfbb609207))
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
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(22,11-22,12); use=FStar.OrdMap.fst(23,6-23,20)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1)))
    :pattern ((HasType (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1) (Tm_type (U_succ @u1))))
    :qid kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
  :named kinding_Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name FStar.OrdSet.cmp; Namespace FStar.OrdSet
(assert
 (! ;; def=FStar.OrdSet.fsti(23,22-23,61); use=FStar.OrdSet.fsti(23,22-23,61)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ab7002f28034b3367f374997a0b53d50 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ab7002f28034b3367f374997a0b53d50))
  :named refinement_kinding_Tm_refine_ab7002f28034b3367f374997a0b53d50))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
; typing_Tm_abs_2c9b638708af026ae072d3cfbb609207
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(23,31-23,39); use=FStar.OrdMap.fst(23,31-23,39)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 @u1 @x2)
     (Tm_arrow_691ba3b0ee09d4bdef69566fca8dc50b @x0 @u1))
    :pattern ((Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 @u1 @x2))
    :qid typing_Tm_abs_2c9b638708af026ae072d3cfbb609207))
  :named typing_Tm_abs_2c9b638708af026ae072d3cfbb609207))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___25 () Universe)
(declare-fun label_1 () Bool)




; x: k -> option v
(declare-fun Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 (Term Universe Term) Term)
; kinding_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(29,12-29,13); use=FStar.OrdMap.fst(29,36-32,12)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
  :named kinding_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(29,12-29,13); use=FStar.OrdMap.fst(29,36-32,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x2 @u3 @x4)))
    :qid FStar.OrdMap_pre_typing_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
  :named FStar.OrdMap_pre_typing_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
; interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(29,12-29,13); use=FStar.OrdMap.fst(29,36-32,12)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x1 @u2 @x3))
     (and
      ;; def=FStar.OrdMap.fst(29,12-29,13); use=FStar.OrdMap.fst(29,36-32,12)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (FStar.Pervasives.Native.option @u2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.OrdMap_interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x1 @u2 @x3)))
    :qid FStar.OrdMap_interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
  :named FStar.OrdMap_interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
(declare-fun Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 (Term Universe Term) Term)
; typing_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(31,31-31,35); use=FStar.OrdMap.fst(31,31-31,35)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x0 @u1 @x2)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x0 @u1 @x2))
    :qid typing_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
  :named typing_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
; interpretation_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(31,31-31,35); use=FStar.OrdMap.fst(31,31-31,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x1 @u2 @x3) @x0)
     (FStar.Pervasives.Native.None @u2 @x3))
    :pattern ((ApplyTT (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
  :named interpretation_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.OrdSet.ordset k f).
;     FStar.OrdSet.empty == b ==>
;     (forall (b:
;         FStar.FunctionalExtensionality.restricted_t k (fun _ -> FStar.Pervasives.Native.option v)).
;         FStar.FunctionalExtensionality.on_domain k (fun _ -> FStar.Pervasives.Native.None) == b ==>
;         (forall (x: k). FStar.OrdSet.mem x b == Some? (b x)))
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___25))
       (HasType @x2 (FStar.OrdSet.cmp @x0)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(29,36-32,12)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.OrdSet.ordset @x0 @x2))
          ;; def=FStar.OrdMap.fst(30,6-30,22); use=FStar.OrdMap.fst(30,6-30,22)
          (= (FStar.OrdSet.empty @x0 @x2) @x3))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(29,36-32,12)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType
              @x4
              (FStar.FunctionalExtensionality.restricted_t
               U_zero
               uu___25
               @x0
               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___25 @x1)))
             ;; def=FStar.OrdMap.fst(31,6-31,36); use=FStar.OrdMap.fst(31,6-31,36)
             (=
              (FStar.FunctionalExtensionality.on_domain
               U_zero
               uu___25
               @x0
               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___25 @x1)
               (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x0 uu___25 @x1))
              @x4))
            ;; def=FStar.OrdMap.fst(23,41-23,73); use=FStar.OrdMap.fst(32,11-32,12)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 @x0)
               ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(32,11-32,12)
               (or
                label_1
                ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(32,11-32,12)
                (=
                 (FStar.OrdSet.mem @x0 @x2 @x5 @x3)
                 (FStar.Pervasives.Native.uu___is_Some uu___25 @x1 (ApplyTT @x4 @x5)))))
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

; QUERY ID: (FStar.OrdMap.empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; x: k -> option v
(declare-fun Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 (Term Universe Term) Term)
; interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9
;;; Fact-ids: Name FStar.OrdMap.empty; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(29,12-29,13); use=FStar.OrdMap.fst(31,19-31,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x1 @u2 @x3))
     (and
      ;; def=FStar.OrdMap.fst(29,12-29,13); use=FStar.OrdMap.fst(31,19-31,20)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (FStar.Pervasives.Native.option @u2 @x3)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.OrdMap_interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x1 @u2 @x3)))
    :qid FStar.OrdMap_interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
  :named FStar.OrdMap_interpretation_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
; kinding_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9
;;; Fact-ids: Name FStar.OrdMap.empty; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(29,12-29,13); use=FStar.OrdMap.fst(31,19-31,20)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
  :named kinding_Tm_arrow_202b24d547338c58613bd2a6ac9c48f9))
(push) ;; push{1
; universe local constant
(declare-fun uu___41 () Universe)
(declare-fun label_1 () Bool)





(declare-fun Tm_abs_447503815cb20a7d83c00b67478d71ad (Term Universe Term Term Term Term) Term)
; typing_Tm_abs_447503815cb20a7d83c00b67478d71ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(35,31-35,63); use=FStar.OrdMap.fst(35,31-35,63)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_447503815cb20a7d83c00b67478d71ad @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_447503815cb20a7d83c00b67478d71ad @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_447503815cb20a7d83c00b67478d71ad))
  :named typing_Tm_abs_447503815cb20a7d83c00b67478d71ad))
; interpretation_Tm_abs_447503815cb20a7d83c00b67478d71ad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(35,31-35,63); use=FStar.OrdMap.fst(35,31-35,63)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_447503815cb20a7d83c00b67478d71ad @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (FStar.OrdSet.mem @x1 @x5 @x0 @x6)))
      (ite
       (= @lb7 (BoxBool true))
       (FStar.Pervasives.Native.Some @u2 @x3 @x4)
       (FStar.Pervasives.Native.None @u2 @x3))))
    :pattern ((ApplyTT (Tm_abs_447503815cb20a7d83c00b67478d71ad @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_447503815cb20a7d83c00b67478d71ad))
  :named interpretation_Tm_abs_447503815cb20a7d83c00b67478d71ad))
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (d: FStar.OrdSet.ordset k f) (x: v).
;   (* - Could not prove post-condition *)
;   forall (b:
;     FStar.FunctionalExtensionality.restricted_t k (fun _ -> FStar.Pervasives.Native.option v)).
;     FStar.FunctionalExtensionality.on_domain k
;       (fun y ->
;           (match FStar.OrdSet.mem y d with
;             | true -> FStar.Pervasives.Native.Some x
;             | _ -> FStar.Pervasives.Native.None)
;           <:
;           FStar.Pervasives.Native.option v) ==
;     b ==>
;     (forall (x: k). FStar.OrdSet.mem x d == Some? (b x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let const_on’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___41))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x2))
       (HasType @x4 @x1))
      ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(34,43-36,12)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType
           @x5
           (FStar.FunctionalExtensionality.restricted_t
            U_zero
            uu___41
            @x0
            (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___41 @x1)))
          ;; def=FStar.OrdMap.fst(35,6-35,64); use=FStar.OrdMap.fst(35,6-35,64)
          (=
           (FStar.FunctionalExtensionality.on_domain
            U_zero
            uu___41
            @x0
            (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___41 @x1)
            (Tm_abs_447503815cb20a7d83c00b67478d71ad @x0 uu___41 @x1 @x4 @x2 @x3))
           @x5))
         ;; def=FStar.OrdMap.fst(23,41-23,73); use=FStar.OrdMap.fst(36,11-36,12)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 @x0)
            ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(36,11-36,12)
            (or
             label_1
             ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(36,11-36,12)
             (=
              (FStar.OrdSet.mem @x0 @x2 @x6 @x3)
              (FStar.Pervasives.Native.uu___is_Some uu___41 @x1 (ApplyTT @x5 @x6)))))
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

; QUERY ID: (FStar.OrdMap.const_on, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.OrdMap.Mk_map (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.OrdMap.Mk_map_@0 (Term) Universe)
; Projector
(declare-fun FStar.OrdMap.Mk_map_@d (Term) Term)
; Projector
(declare-fun FStar.OrdMap.Mk_map_@f (Term) Term)
; Projector
(declare-fun FStar.OrdMap.Mk_map_@k (Term) Term)
; Projector
(declare-fun FStar.OrdMap.Mk_map_@m (Term) Term)
; Projector
(declare-fun FStar.OrdMap.Mk_map_@v (Term) Term)
(declare-fun FStar.OrdMap.__proj__Mk_map__item__d (Universe Term Term Term Term) Term)
(declare-fun FStar.OrdMap.__proj__Mk_map__item__m (Universe Term Term Term Term) Term)
(declare-fun FStar.OrdMap.__proj__Mk_map__item__m@tok (Universe) Term)
(declare-fun FStar.OrdMap.insert (Term Term Term Term) Term)
(declare-fun FStar.OrdMap.map_t (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.OrdMap.ordmap (Universe Term Term Term) Term)
; token
(declare-fun FStar.OrdMap.ordmap@tok (Universe) Term)
(declare-fun FStar.OrdSet.singleton (Term Term Term) Term)
(declare-fun FStar.OrdSet.union (Term Term Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
; projectee: ordmap k v f -> map_t k v f projectee.d
(declare-fun Tm_arrow_534322ed146fcb1512ab5ac799b0a193 (Universe) Term)
(declare-fun Tm_refine_6ec8c74fdfbdd1215c6085768882725e (Universe Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.OrdMap.Mk_map ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 143)
  (=
   __@x0
   (FStar.OrdMap.Mk_map
    (FStar.OrdMap.Mk_map_@0 __@x0)
    (FStar.OrdMap.Mk_map_@k __@x0)
    (FStar.OrdMap.Mk_map_@v __@x0)
    (FStar.OrdMap.Mk_map_@f __@x0)
    (FStar.OrdMap.Mk_map_@d __@x0)
    (FStar.OrdMap.Mk_map_@m __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.OrdMap.select; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_d61f062b081c0a04d6f185ff093ee1a7))
  :named @kick_partial_app_d61f062b081c0a04d6f185ff093ee1a7))
; interpretation_Tm_arrow_534322ed146fcb1512ab5ac799b0a193
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__m; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(26,15-27,43); use=FStar.OrdMap.fst(26,15-27,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_534322ed146fcb1512ab5ac799b0a193 @u1))
     (and
      ;; def=FStar.OrdMap.fst(26,15-27,43); use=FStar.OrdMap.fst(26,15-27,43)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.OrdSet.cmp @x2))
          (HasType @x5 (FStar.OrdMap.ordmap @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (FStar.OrdMap.map_t
           @u1
           @x2
           @x3
           @x4
           (FStar.OrdMap.__proj__Mk_map__item__d @u1 @x2 @x3 @x4 @x5))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.OrdMap_interpretation_Tm_arrow_534322ed146fcb1512ab5ac799b0a193.1))
      (IsTotFun @x0)
      ;; def=FStar.OrdMap.fst(26,15-27,43); use=FStar.OrdMap.fst(26,15-27,43)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.OrdMap_interpretation_Tm_arrow_534322ed146fcb1512ab5ac799b0a193.2))
      ;; def=FStar.OrdMap.fst(26,15-27,43); use=FStar.OrdMap.fst(26,15-27,43)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Prims.eqtype) (HasType @x3 (Tm_type @u1)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.OrdMap_interpretation_Tm_arrow_534322ed146fcb1512ab5ac799b0a193.3))
      ;; def=FStar.OrdMap.fst(26,15-27,43); use=FStar.OrdMap.fst(26,15-27,43)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Prims.eqtype)
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.OrdSet.cmp @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.OrdMap_interpretation_Tm_arrow_534322ed146fcb1512ab5ac799b0a193.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_534322ed146fcb1512ab5ac799b0a193 @u1)))
    :qid FStar.OrdMap_interpretation_Tm_arrow_534322ed146fcb1512ab5ac799b0a193))
  :named FStar.OrdMap_interpretation_Tm_arrow_534322ed146fcb1512ab5ac799b0a193))
; Constructor distinct
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 143 (Term_constr_id (FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.OrdMap.Mk_map))
  :named constructor_distinct_FStar.OrdMap.Mk_map))
; Constructor distinct
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(26,5-26,11); use=FStar.OrdMap.fst(26,5-26,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 136 (Term_constr_id (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.OrdMap.ordmap))
  :named constructor_distinct_FStar.OrdMap.ordmap))
; data constructor typing elim
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.OrdMap.ordmap @u1 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x7 Prims.eqtype)
      (HasTypeFuel @u0 @x8 (Tm_type @u1))
      (HasTypeFuel @u0 @x9 (FStar.OrdSet.cmp @x7))
      (HasTypeFuel @u0 @x5 (FStar.OrdSet.ordset @x7 @x9))
      (HasTypeFuel @u0 @x6 (FStar.OrdMap.map_t @u1 @x7 @x8 @x9 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.OrdMap.ordmap @u1 @x7 @x8 @x9)))
    :qid data_elim_FStar.OrdMap.Mk_map))
  :named data_elim_FStar.OrdMap.Mk_map))
; data constructor typing intro
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 Prims.eqtype)
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (FStar.OrdSet.cmp @x2))
      (HasTypeFuel @u0 @x5 (FStar.OrdSet.ordset @x2 @x4))
      (HasTypeFuel @u0 @x6 (FStar.OrdMap.map_t @u1 @x2 @x3 @x4 @x5)))
     (HasTypeFuel
      @u0
      (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.OrdMap.ordmap @u1 @x2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.OrdMap.ordmap @u1 @x2 @x3 @x4)))
    :qid data_typing_intro_FStar.OrdMap.Mk_map@tok))
  :named data_typing_intro_FStar.OrdMap.Mk_map@tok))
; Equation for FStar.OrdMap.insert
;;; Fact-ids: Name FStar.OrdMap.insert; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(40,4-40,10); use=FStar.OrdMap.fst(40,4-40,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdMap.insert @x0 @x1 @x2 @x3)
     (FStar.OrdSet.union @x0 @x1 (FStar.OrdSet.singleton @x0 @x1 @x2) @x3))
    :pattern ((FStar.OrdMap.insert @x0 @x1 @x2 @x3))
    :qid equation_FStar.OrdMap.insert))
  :named equation_FStar.OrdMap.insert))
; Equation for FStar.OrdMap.map_t
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(22,4-22,9); use=FStar.OrdMap.fst(22,4-22,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.map_t @u0 @x1 @x2 @x3 @x4)
     (Tm_refine_6ec8c74fdfbdd1215c6085768882725e @u0 @x1 @x3 @x4 @x2))
    :pattern ((FStar.OrdMap.map_t @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.OrdMap.map_t))
  :named equation_FStar.OrdMap.map_t))
; fresh token
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe))
   (! (= 137 (Term_constr_id (FStar.OrdMap.ordmap@tok @u0)))
    :pattern ((FStar.OrdMap.ordmap@tok @u0))
    :qid fresh_token_FStar.OrdMap.ordmap@tok))
  :named fresh_token_FStar.OrdMap.ordmap@tok))
; inversion axiom
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(26,5-26,11); use=FStar.OrdMap.fst(26,5-26,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.OrdMap.ordmap @u2 @x3 @x4 @x5))
     (and
      (is-FStar.OrdMap.Mk_map @x1)
      (= @u2 (FStar.OrdMap.Mk_map_@0 @x1))
      (= @x3 (FStar.OrdMap.Mk_map_@k @x1))
      (= @x4 (FStar.OrdMap.Mk_map_@v @x1))
      (= @x5 (FStar.OrdMap.Mk_map_@f @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.OrdMap.ordmap @u2 @x3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.OrdMap.ordmap))
  :named fuel_guarded_inversion_FStar.OrdMap.ordmap))
; function token typing
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__m; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,28-27,29); use=FStar.OrdMap.fst(27,28-27,29)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0)
     (Tm_arrow_534322ed146fcb1512ab5ac799b0a193 @u0))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m@tok @u0))
    :qid function_token_typing_FStar.OrdMap.__proj__Mk_map__item__m))
  :named function_token_typing_FStar.OrdMap.__proj__Mk_map__item__m))
; haseq for Tm_refine_6ec8c74fdfbdd1215c6085768882725e
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(23,2-23,74); use=FStar.OrdMap.fst(23,2-23,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max U_zero @u0)
       (Tm_refine_6ec8c74fdfbdd1215c6085768882725e @u0 @x1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq
       (U_max U_zero @u0)
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        @u0
        @x1
        (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x1 @u0 @x4)))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max U_zero @u0)
        (Tm_refine_6ec8c74fdfbdd1215c6085768882725e @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6ec8c74fdfbdd1215c6085768882725e))
  :named haseqTm_refine_6ec8c74fdfbdd1215c6085768882725e))
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! (and
   ;; def=FStar.OrdMap.fst(26,5-26,11); use=FStar.OrdMap.fst(26,5-26,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.OrdMap.ordmap@tok @u0))
     :pattern ((FStar.OrdMap.ordmap@tok @u0))
     :qid kinding_FStar.OrdMap.ordmap@tok))
   ;; def=FStar.OrdMap.fst(26,5-26,11); use=FStar.OrdMap.fst(26,5-26,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.OrdMap.ordmap@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.OrdMap.ordmap@tok @u0) @x1))
     :qid kinding_FStar.OrdMap.ordmap@tok.1))
   ;; def=FStar.OrdMap.fst(26,5-26,11); use=FStar.OrdMap.fst(26,5-26,11)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.OrdMap.ordmap@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (FStar.OrdMap.ordmap@tok @u0) @x1) @x2))
     :qid kinding_FStar.OrdMap.ordmap@tok.2))
   ;; def=FStar.OrdMap.fst(26,5-26,11); use=FStar.OrdMap.fst(26,5-26,11)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x1 Prims.eqtype)
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (FStar.OrdSet.cmp @x1)))
      (HasType (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3) (Tm_type @u0)))
     :pattern ((FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
     :qid kinding_FStar.OrdMap.ordmap@tok.3)))
  :named kinding_FStar.OrdMap.ordmap@tok))
; kinding_Tm_arrow_534322ed146fcb1512ab5ac799b0a193
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__m; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(26,15-27,43); use=FStar.OrdMap.fst(26,15-27,43)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_534322ed146fcb1512ab5ac799b0a193 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_534322ed146fcb1512ab5ac799b0a193 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_534322ed146fcb1512ab5ac799b0a193))
  :named kinding_Tm_arrow_534322ed146fcb1512ab5ac799b0a193))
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
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
; Projector equation
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__d; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,12-27,13); use=FStar.OrdMap.fst(27,12-27,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4) (FStar.OrdMap.Mk_map_@d @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4))
    :qid proj_equation_FStar.OrdMap.Mk_map_@d))
  :named proj_equation_FStar.OrdMap.Mk_map_@d))
; Projector equation
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__m; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,28-27,29); use=FStar.OrdMap.fst(27,28-27,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4) (FStar.OrdMap.Mk_map_@m @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid proj_equation_FStar.OrdMap.Mk_map_@m))
  :named proj_equation_FStar.OrdMap.Mk_map_@m))
; Projection inverse
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.OrdMap.Mk_map_@0 (FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.OrdMap.Mk_map_@0))
  :named projection_inverse_FStar.OrdMap.Mk_map_@0))
; Projection inverse
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.OrdMap.Mk_map_@d (FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.OrdMap.Mk_map_@d))
  :named projection_inverse_FStar.OrdMap.Mk_map_@d))
; Projection inverse
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.OrdMap.Mk_map_@f (FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.OrdMap.Mk_map_@f))
  :named projection_inverse_FStar.OrdMap.Mk_map_@f))
; Projection inverse
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.OrdMap.Mk_map_@k (FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5)) @x1)
    :pattern ((FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.OrdMap.Mk_map_@k))
  :named projection_inverse_FStar.OrdMap.Mk_map_@k))
; Projection inverse
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.OrdMap.Mk_map_@m (FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.OrdMap.Mk_map_@m))
  :named projection_inverse_FStar.OrdMap.Mk_map_@m))
; Projection inverse
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.OrdMap.Mk_map_@v (FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((FStar.OrdMap.Mk_map @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.OrdMap.Mk_map_@v))
  :named projection_inverse_FStar.OrdMap.Mk_map_@v))
; refinement_interpretation
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(23,2-23,74); use=FStar.OrdMap.fst(23,2-23,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6ec8c74fdfbdd1215c6085768882725e @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.FunctionalExtensionality.restricted_t
        U_zero
        @u2
        @x3
        (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x3 @u2 @x6)))
      ;; def=FStar.OrdMap.fst(23,41-23,73); use=FStar.OrdMap.fst(23,41-23,73)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x3)
         ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(23,51-23,73)
         (=
          (FStar.OrdSet.mem @x3 @x4 @x7 @x5)
          (FStar.Pervasives.Native.uu___is_Some @u2 @x6 (ApplyTT @x1 @x7))))
        :qid refinement_interpretation_Tm_refine_6ec8c74fdfbdd1215c6085768882725e.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6ec8c74fdfbdd1215c6085768882725e @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6ec8c74fdfbdd1215c6085768882725e))
  :named refinement_interpretation_Tm_refine_6ec8c74fdfbdd1215c6085768882725e))
; refinement kinding
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(23,2-23,74); use=FStar.OrdMap.fst(23,2-23,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_6ec8c74fdfbdd1215c6085768882725e @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_max U_zero @u0)))
    :pattern
     ((HasType
       (Tm_refine_6ec8c74fdfbdd1215c6085768882725e @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_max U_zero @u0))))
    :qid refinement_kinding_Tm_refine_6ec8c74fdfbdd1215c6085768882725e))
  :named refinement_kinding_Tm_refine_6ec8c74fdfbdd1215c6085768882725e))
; subterm ordering
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,4-27,10); use=FStar.OrdMap.fst(27,4-27,10)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.OrdMap.ordmap @u1 @x7 @x8 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.OrdMap.Mk_map @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.OrdMap.ordmap @u1 @x7 @x8 @x9)))
    :qid subterm_ordering_FStar.OrdMap.Mk_map))
  :named subterm_ordering_FStar.OrdMap.Mk_map))
; Name-token correspondence
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__m; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,28-27,29); use=FStar.OrdMap.fst(27,28-27,29)
  (forall ((@u0 Universe))
   (! ;; def=FStar.OrdMap.fst(27,28-27,29); use=FStar.OrdMap.fst(27,28-27,29)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
        @x4)
       (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.OrdMap.__proj__Mk_map__item__m.1))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m@tok @u0))
    :qid token_correspondence_FStar.OrdMap.__proj__Mk_map__item__m))
  :named token_correspondence_FStar.OrdMap.__proj__Mk_map__item__m))
; name-token correspondence
;;; Fact-ids: Name FStar.OrdMap.ordmap; Namespace FStar.OrdMap; Name FStar.OrdMap.Mk_map; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(26,5-26,11); use=FStar.OrdMap.fst(26,5-26,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.ordmap@tok @u0) @x1) @x2) @x3)
     (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.ordmap@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.OrdMap.ordmap@tok))
  :named token_correspondence_FStar.OrdMap.ordmap@tok))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__d; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,12-27,13); use=FStar.OrdMap.fst(27,12-27,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4)
      (FStar.OrdSet.ordset @x1 @x3)))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.__proj__Mk_map__item__d))
  :named typing_FStar.OrdMap.__proj__Mk_map__item__d))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.__proj__Mk_map__item__m; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(27,28-27,29); use=FStar.OrdMap.fst(27,28-27,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
      (FStar.OrdMap.map_t @u0 @x1 @x2 @x3 (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4))))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.__proj__Mk_map__item__m))
  :named typing_FStar.OrdMap.__proj__Mk_map__item__m))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.insert; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(40,4-40,10); use=FStar.OrdMap.fst(40,4-40,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.OrdSet.cmp @x0))
      (HasType @x2 @x0)
      (HasType @x3 (FStar.OrdSet.ordset @x0 @x1)))
     (HasType (FStar.OrdMap.insert @x0 @x1 @x2 @x3) (FStar.OrdSet.ordset @x0 @x1)))
    :pattern ((FStar.OrdMap.insert @x0 @x1 @x2 @x3))
    :qid typing_FStar.OrdMap.insert))
  :named typing_FStar.OrdMap.insert))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.map_t; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(22,4-22,9); use=FStar.OrdMap.fst(22,4-22,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x3)))
     (HasType (FStar.OrdMap.map_t @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :pattern ((FStar.OrdMap.map_t @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.map_t))
  :named typing_FStar.OrdMap.map_t))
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
; universe local constant
(declare-fun uu___48 () Universe)
(declare-fun label_1 () Bool)




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_24fe03f7462c51515053914f95e810cc))
  :named @kick_partial_app_24fe03f7462c51515053914f95e810cc))

(declare-fun Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 (Term Universe Term Term Term Term Term) Term)
; typing_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(44,37-44,80); use=FStar.OrdMap.fst(44,37-44,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
  :named typing_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
; interpretation_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(44,37-44,80); use=FStar.OrdMap.fst(44,37-44,80)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x1 @u2 @x3 @x4 @x5 @x6 @x7) @x0)
     (let ((@lb8 (Prims.op_Equality @x1 @x0 @x7)))
      (ite
       (= @lb8 (BoxBool true))
       (FStar.Pervasives.Native.Some @u2 @x3 @x4)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u2) @x1) @x3) @x5)
         @x6)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x1 @u2 @x3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
  :named interpretation_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.OrdSet.ordset k f).
;     FStar.OrdMap.insert x m.d == b ==>
;     (forall (b:
;         FStar.FunctionalExtensionality.restricted_t k (fun _ -> FStar.Pervasives.Native.option v)).
;         FStar.FunctionalExtensionality.on_domain k
;           (fun x' ->
;               (match x' = x with
;                 | true -> FStar.Pervasives.Native.Some y
;                 | _ -> m.m x')
;               <:
;               FStar.Pervasives.Native.option v) ==
;         b ==>
;         (forall (x: k). FStar.OrdSet.mem x b == Some? (b x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let update’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___48))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 (FStar.OrdMap.ordmap uu___48 @x0 @x1 @x2)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(42,43-45,14)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (FStar.OrdSet.ordset @x0 @x2))
          ;; def=FStar.OrdMap.fst(43,6-43,33); use=FStar.OrdMap.fst(43,6-43,33)
          (=
           (FStar.OrdMap.insert
            @x0
            @x2
            @x3
            (FStar.OrdMap.__proj__Mk_map__item__d uu___48 @x0 @x1 @x2 @x5))
           @x6))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(42,43-45,14)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType
              @x7
              (FStar.FunctionalExtensionality.restricted_t
               U_zero
               uu___48
               @x0
               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___48 @x1)))
             ;; def=FStar.OrdMap.fst(44,6-44,81); use=FStar.OrdMap.fst(44,6-44,81)
             (=
              (FStar.FunctionalExtensionality.on_domain
               U_zero
               uu___48
               @x0
               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___48 @x1)
               (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x0 uu___48 @x1 @x4 @x2 @x5 @x3))
              @x7))
            ;; def=FStar.OrdMap.fst(23,41-23,73); use=FStar.OrdMap.fst(45,12-45,14)
            (forall ((@x8 Term))
             (! (implies
               (HasType @x8 @x0)
               ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(45,12-45,14)
               (or
                label_1
                ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(45,12-45,14)
                (=
                 (FStar.OrdSet.mem @x0 @x2 @x8 @x6)
                 (FStar.Pervasives.Native.uu___is_Some uu___48 @x1 (ApplyTT @x7 @x8)))))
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

; QUERY ID: (FStar.OrdMap.update, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.remove (Term Term Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.OrdMap.update; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_cff7647463762b6a1248807c46e68fb7))
  :named @kick_partial_app_cff7647463762b6a1248807c46e68fb7))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
(push) ;; push{1
; universe local constant
(declare-fun uu___45 () Universe)
(declare-fun label_1 () Bool)




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_10a9e532968626fb5603b573d5da5dbc))
  :named @kick_partial_app_10a9e532968626fb5603b573d5da5dbc))

(declare-fun Tm_abs_3214a56b775c26856ad7dece45331638 (Term Universe Term Term Term Term) Term)
; typing_Tm_abs_3214a56b775c26856ad7dece45331638
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(53,33-53,74); use=FStar.OrdMap.fst(53,33-53,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_3214a56b775c26856ad7dece45331638 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_3214a56b775c26856ad7dece45331638 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_3214a56b775c26856ad7dece45331638))
  :named typing_Tm_abs_3214a56b775c26856ad7dece45331638))
; interpretation_Tm_abs_3214a56b775c26856ad7dece45331638
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fst(53,33-53,74); use=FStar.OrdMap.fst(53,33-53,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_3214a56b775c26856ad7dece45331638 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (Prims.op_Equality @x1 @x0 @x6)))
      (ite
       (= @lb7 (BoxBool true))
       (FStar.Pervasives.Native.None @u2 @x3)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u2) @x1) @x3) @x4)
         @x5)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_3214a56b775c26856ad7dece45331638 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_3214a56b775c26856ad7dece45331638))
  :named interpretation_Tm_abs_3214a56b775c26856ad7dece45331638))
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (x: k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.OrdSet.ordset k f).
;     FStar.OrdSet.remove x m.d == b ==>
;     (forall (b:
;         FStar.FunctionalExtensionality.restricted_t k (fun _ -> FStar.Pervasives.Native.option v)).
;         FStar.FunctionalExtensionality.on_domain k
;           (fun x' ->
;               (match x' = x with
;                 | true -> FStar.Pervasives.Native.None
;                 | _ -> m.m x')
;               <:
;               FStar.Pervasives.Native.option v) ==
;         b ==>
;         (forall (x: k). FStar.OrdSet.mem x b == Some? (b x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let remove’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___45))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.OrdMap.ordmap uu___45 @x0 @x1 @x2)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(51,41-54,14)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.OrdSet.ordset @x0 @x2))
          ;; def=FStar.OrdMap.fst(52,6-52,33); use=FStar.OrdMap.fst(52,6-52,33)
          (=
           (FStar.OrdSet.remove
            @x0
            @x2
            @x3
            (FStar.OrdMap.__proj__Mk_map__item__d uu___45 @x0 @x1 @x2 @x4))
           @x5))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(51,41-54,14)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType
              @x6
              (FStar.FunctionalExtensionality.restricted_t
               U_zero
               uu___45
               @x0
               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___45 @x1)))
             ;; def=FStar.OrdMap.fst(53,6-53,75); use=FStar.OrdMap.fst(53,6-53,75)
             (=
              (FStar.FunctionalExtensionality.on_domain
               U_zero
               uu___45
               @x0
               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___45 @x1)
               (Tm_abs_3214a56b775c26856ad7dece45331638 @x0 uu___45 @x1 @x2 @x4 @x3))
              @x6))
            ;; def=FStar.OrdMap.fst(23,41-23,73); use=FStar.OrdMap.fst(54,12-54,14)
            (forall ((@x7 Term))
             (! (implies
               (HasType @x7 @x0)
               ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(54,12-54,14)
               (or
                label_1
                ;; def=FStar.OrdMap.fst(23,51-23,73); use=FStar.OrdMap.fst(54,12-54,14)
                (=
                 (FStar.OrdSet.mem @x0 @x2 @x7 @x5)
                 (FStar.Pervasives.Native.uu___is_Some uu___45 @x1 (ApplyTT @x6 @x7)))))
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

; QUERY ID: (FStar.OrdMap.remove, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdSet.choose (Term Term Term) Term)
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
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name FStar.OrdMap.remove; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_105af44b14e209367e68c427bec315f0))
  :named @kick_partial_app_105af44b14e209367e68c427bec315f0))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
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
(declare-fun uu___36 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_207c667b9d348f3bb5cff5e3e9745083))
  :named @kick_partial_app_207c667b9d348f3bb5cff5e3e9745083))
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (FStar.Pervasives.Native.option (k & v))).
;     (forall (x: FStar.Pervasives.Native.option (k & v)). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(None? (FStar.OrdSet.choose m.d)) /\ ~(Some? (FStar.OrdSet.choose m.d)) ==> Prims.l_False) /\
;     (~(None? (FStar.OrdSet.choose m.d)) ==>
;       (forall (b: k). FStar.OrdSet.choose m.d == FStar.Pervasives.Native.Some b ==> Some? (m.m b)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let choose’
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
       (HasType @x1 (Tm_type uu___36))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdMap.ordmap uu___36 @x0 @x1 @x2)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (Prims.pure_post
            uu___36
            (FStar.Pervasives.Native.option
             uu___36
             (FStar.Pervasives.Native.tuple2 U_zero uu___36 @x0 @x1))))
          ;; def=Prims.fst(368,29-368,90); use=FStar.OrdMap.fst(57,2-59,51)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMap.fst(57,2-59,51)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMap.fst(57,2-59,51)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMap.fst(57,2-59,51)
         (and
          (implies
           ;; def=FStar.OrdMap.fst(57,8-57,35); use=FStar.OrdMap.fst(57,8-57,35)
           (and
            ;; def=FStar.OrdMap.fst(57,8-57,35); use=FStar.OrdMap.fst(57,8-57,35)
            (not
             ;; def=FStar.OrdMap.fst(57,8-57,35); use=FStar.OrdMap.fst(57,8-57,35)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_None
               U_zero
               @x0
               (FStar.OrdSet.choose
                @x0
                @x2
                (FStar.OrdMap.__proj__Mk_map__item__d uu___36 @x0 @x1 @x2 @x3)))))
            ;; def=FStar.OrdMap.fst(57,8-57,35); use=FStar.OrdMap.fst(57,8-57,35)
            (not
             ;; def=FStar.OrdMap.fst(57,8-57,35); use=FStar.OrdMap.fst(57,8-57,35)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_Some
               U_zero
               @x0
               (FStar.OrdSet.choose
                @x0
                @x2
                (FStar.OrdMap.__proj__Mk_map__item__d uu___36 @x0 @x1 @x2 @x3))))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.OrdMap.fst(57,2-59,51)
           (not
            ;; def=FStar.OrdMap.fst(57,8-57,35); use=FStar.OrdMap.fst(57,8-57,35)
            (BoxBool_proj_0
             (FStar.Pervasives.Native.uu___is_None
              U_zero
              @x0
              (FStar.OrdSet.choose
               @x0
               @x2
               (FStar.OrdMap.__proj__Mk_map__item__d uu___36 @x0 @x1 @x2 @x3)))))
           ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(57,2-59,51)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 @x0)
               ;; def=FStar.OrdMap.fst(57,8-59,12); use=FStar.OrdMap.fst(57,8-59,12)
               (=
                (FStar.OrdSet.choose
                 @x0
                 @x2
                 (FStar.OrdMap.__proj__Mk_map__item__d uu___36 @x0 @x1 @x2 @x3))
                (FStar.Pervasives.Native.Some U_zero @x0 @x5)))
              ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fst(59,33-59,50)
              (or
               label_2
               ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fst(59,33-59,50)
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___36
                 @x1
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok uu___36) @x0) @x1)
                    @x2)
                   @x3)
                  @x5)))))
             :qid @query.3)))))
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

; QUERY ID: (FStar.OrdMap.choose, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.equal (Universe Term Term Term Term Term) Term)
(declare-fun FStar.OrdMap.select (Universe Term Term Term Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_30450a15bccdba3be81431acb356a391 (Term Universe Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.OrdMap.choose; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((FStar.OrdMap.__proj__Mk_map__item__m @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_b35d4fd19c821af50efb707ac8da7d89))
  :named @kick_partial_app_b35d4fd19c821af50efb707ac8da7d89))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.OrdMap.equal
;;; Fact-ids: Name FStar.OrdMap.equal; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(63,4-63,9); use=FStar.OrdMap.fst(63,4-63,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall U_zero @x1 (Tm_abs_30450a15bccdba3be81431acb356a391 @x1 @u0 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.OrdMap.equal))
  :named defn_equation_FStar.OrdMap.equal))
; Equation for FStar.OrdMap.equal
;;; Fact-ids: Name FStar.OrdMap.equal; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(63,4-63,9); use=FStar.OrdMap.fst(63,4-63,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=FStar.OrdMap.fst(64,2-64,56); use=FStar.OrdMap.fst(64,2-64,56)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x1)
        ;; def=FStar.OrdMap.fst(64,12-64,56); use=FStar.OrdMap.fst(64,12-64,56)
        (=
         (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x4)
         (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x5)))
       :qid equation_FStar.OrdMap.equal.1)))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.OrdMap.equal))
  :named equation_FStar.OrdMap.equal))
; Equation for FStar.OrdMap.select
;;; Fact-ids: Name FStar.OrdMap.select; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(38,4-38,10); use=FStar.OrdMap.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
       @x5)
      @x4))
    :pattern ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.OrdMap.select))
  :named equation_FStar.OrdMap.select))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; interpretation_Tm_abs_30450a15bccdba3be81431acb356a391
;;; Fact-ids: Name FStar.OrdMap.equal; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(64,2-64,56); use=FStar.OrdMap.fst(64,2-64,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_30450a15bccdba3be81431acb356a391 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.eq2
      @u2
      (FStar.Pervasives.Native.option @u2 @x3)
      (FStar.OrdMap.select @u2 @x1 @x3 @x4 @x0 @x5)
      (FStar.OrdMap.select @u2 @x1 @x3 @x4 @x0 @x6)))
    :pattern ((ApplyTT (Tm_abs_30450a15bccdba3be81431acb356a391 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_30450a15bccdba3be81431acb356a391))
  :named interpretation_Tm_abs_30450a15bccdba3be81431acb356a391))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.OrdMap.equal; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(64,2-64,56); use=FStar.OrdMap.fst(64,2-64,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero @x0 (Tm_abs_30450a15bccdba3be81431acb356a391 @x0 @u1 @x2 @x3 @x4 @x5)))
     ;; def=FStar.OrdMap.fst(64,2-64,56); use=FStar.OrdMap.fst(64,2-64,56)
     (forall ((@x6 Term))
      (! (implies
        (HasType @x6 @x0)
        ;; def=FStar.OrdMap.fst(64,12-64,56); use=FStar.OrdMap.fst(64,12-64,56)
        (=
         (FStar.OrdMap.select @u1 @x0 @x2 @x3 @x6 @x4)
         (FStar.OrdMap.select @u1 @x0 @x2 @x3 @x6 @x5)))
       :qid l_quant_interp_9873d8f775607c612f53d7be2757ad3e.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero @x0 (Tm_abs_30450a15bccdba3be81431acb356a391 @x0 @u1 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_9873d8f775607c612f53d7be2757ad3e))
  :named l_quant_interp_9873d8f775607c612f53d7be2757ad3e))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.equal; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(63,4-63,9); use=FStar.OrdMap.fst(63,4-63,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.equal))
  :named typing_FStar.OrdMap.equal))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.select; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(38,4-38,10); use=FStar.OrdMap.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5) (FStar.Pervasives.Native.option @u0 @x2)))
    :pattern ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.select))
  :named typing_FStar.OrdMap.select))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; typing_Tm_abs_30450a15bccdba3be81431acb356a391
;;; Fact-ids: Name FStar.OrdMap.equal; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(64,2-64,56); use=FStar.OrdMap.fst(64,2-64,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_30450a15bccdba3be81431acb356a391 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_30450a15bccdba3be81431acb356a391 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_30450a15bccdba3be81431acb356a391))
  :named typing_Tm_abs_30450a15bccdba3be81431acb356a391))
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
(declare-fun uu___139 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (m1: FStar.OrdMap.ordmap k v f)
;   (m2: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: k). FStar.OrdMap.select x m1 == FStar.OrdMap.select x m2) /\
;     (forall (pure_result: Prims.unit). FStar.OrdMap.equal m1 m2 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_intro’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___139))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdMap.ordmap uu___139 @x0 @x1 @x2))
       (HasType @x4 (FStar.OrdMap.ordmap uu___139 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.OrdMap.fsti(52,33-52,89); use=FStar.OrdMap.fst(66,46-66,48)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 @x0)
             ;; def=FStar.OrdMap.fsti(52,44-52,88); use=FStar.OrdMap.fst(66,46-66,48)
             (=
              (FStar.OrdMap.select uu___139 @x0 @x1 @x2 @x6 @x3)
              (FStar.OrdMap.select uu___139 @x0 @x1 @x2 @x6 @x4)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(66,46-66,48)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdMap.fsti(53,31-53,44); use=FStar.OrdMap.fst(66,46-66,48)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(53,31-53,44); use=FStar.OrdMap.fst(66,46-66,48)
               (Valid
                ;; def=FStar.OrdMap.fsti(53,31-53,44); use=FStar.OrdMap.fst(66,46-66,48)
                (FStar.OrdMap.equal uu___139 @x0 @x1 @x2 @x3 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(66,46-66,48)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(66,46-66,48)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(66,46-66,48)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(66,46-66,48)
               (ApplyTT @x5 @x6)))
            :qid @query.3)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.OrdMap.eq_intro, 1)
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
; Lemma: FStar.OrdMap.eq_intro
;;; Fact-ids: Name FStar.OrdMap.eq_intro; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(52,33-52,89); use=FStar.OrdMap.fst(66,4-66,12)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         ;; def=FStar.OrdMap.fsti(52,44-52,88); use=FStar.OrdMap.fst(66,4-66,12)
         (=
          (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x4)
          (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x5)))
        :qid lemma_FStar.OrdMap.eq_intro.1)))
     ;; def=FStar.OrdMap.fsti(53,31-53,44); use=FStar.OrdMap.fst(66,4-66,12)
     (Valid
      ;; def=FStar.OrdMap.fsti(53,31-53,44); use=FStar.OrdMap.fst(66,4-66,12)
      (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.eq_intro))
  :named lemma_FStar.OrdMap.eq_intro))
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
; universe local constant
(declare-fun uu___99 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (m1: FStar.OrdMap.ordmap k v f)
;   (m2: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.OrdMap.equal m1 m2 /\ (forall (pure_result: Prims.unit). m1 == m2 ==> p pure_result) ==>
;     (forall (b: FStar.OrdMap.ordmap k v f).
;         m1 == b ==>
;         (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;             b == FStar.OrdMap.Mk_map b b ==>
;             (forall (b: FStar.OrdMap.ordmap k v f).
;                 m2 == b ==>
;                 (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;                     b == FStar.OrdMap.Mk_map b b ==>
;                     FStar.FunctionalExtensionality.feq b b /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.FunctionalExtensionality.feq b b ==>
;                         FStar.OrdSet.equal b b /\
;                         (forall (pure_result: Prims.unit).
;                             b = b ==> (forall (any_result: Prims.unit). p any_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_lemma’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___99))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdMap.ordmap uu___99 @x0 @x1 @x2))
       (HasType @x4 (FStar.OrdMap.ordmap uu___99 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.OrdMap.fsti(57,33-57,46); use=FStar.OrdMap.fst(68,45-73,4)
          (Valid
           ;; def=FStar.OrdMap.fsti(57,33-57,46); use=FStar.OrdMap.fst(68,45-73,4)
           (FStar.OrdMap.equal uu___99 @x0 @x1 @x2 @x3 @x4))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(68,45-73,4)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdMap.fsti(58,31-58,41); use=FStar.OrdMap.fst(68,45-73,4)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(58,31-58,41); use=FStar.OrdMap.fst(68,45-73,4)
               (= @x3 @x4)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(68,45-73,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(68,45-73,4)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(68,45-73,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(68,45-73,4)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(68,45-73,4)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (FStar.OrdMap.ordmap uu___99 @x0 @x1 @x2))
             ;; def=FStar.OrdMap.fst(68,38-69,18); use=FStar.OrdMap.fst(69,6-69,23)
             (= @x3 @x6))
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(68,45-73,4)
            (forall ((@x7 Term))
             (! (implies
               (HasType @x7 (FStar.OrdSet.ordset @x0 @x2))
               ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(68,45-73,4)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (FStar.OrdMap.map_t uu___99 @x0 @x1 @x2 @x7))
                   ;; def=FStar.OrdMap.fst(69,6-69,18); use=FStar.OrdMap.fst(69,6-69,18)
                   (= @x6 (FStar.OrdMap.Mk_map uu___99 @x0 @x1 @x2 @x7 @x8)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(68,45-73,4)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.OrdMap.ordmap uu___99 @x0 @x1 @x2))
                      ;; def=FStar.OrdMap.fst(68,41-70,18); use=FStar.OrdMap.fst(70,6-70,23)
                      (= @x4 @x9))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(68,45-73,4)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType @x10 (FStar.OrdSet.ordset @x0 @x2))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(68,45-73,4)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (FStar.OrdMap.map_t uu___99 @x0 @x1 @x2 @x10))
                            ;; def=FStar.OrdMap.fst(70,6-70,18); use=FStar.OrdMap.fst(70,6-70,18)
                            (= @x9 (FStar.OrdMap.Mk_map uu___99 @x0 @x1 @x2 @x10 @x11)))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.OrdMap.fst(71,10-71,13)
                           (and
                            ;; def=FStar.OrdMap.fst(71,14-71,25); use=FStar.OrdMap.fst(71,10-71,13)
                            (or
                             label_3
                             ;; def=FStar.OrdMap.fst(71,14-71,25); use=FStar.OrdMap.fst(71,10-71,13)
                             (Valid
                              ;; def=FStar.OrdMap.fst(71,14-71,25); use=FStar.OrdMap.fst(71,10-71,13)
                              (FStar.FunctionalExtensionality.feq
                               U_zero
                               uu___99
                               @x0
                               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___99 @x1)
                               @x8
                               @x11)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(71,10-71,13)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.unit)
                                ;; def=FStar.OrdMap.fst(71,14-71,25); use=FStar.OrdMap.fst(71,10-71,13)
                                (Valid
                                 ;; def=FStar.OrdMap.fst(71,14-71,25); use=FStar.OrdMap.fst(71,10-71,13)
                                 (FStar.FunctionalExtensionality.feq
                                  U_zero
                                  uu___99
                                  @x0
                                  (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___99 @x1)
                                  @x8
                                  @x11)))
                               ;; def=Prims.fst(409,29-409,97); use=FStar.OrdMap.fst(72,17-72,25)
                               (and
                                ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdMap.fst(72,17-72,25)
                                (or
                                 label_4
                                 ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdMap.fst(72,17-72,25)
                                 (Valid
                                  ;; def=FStar.OrdSet.fsti(96,33-96,46); use=FStar.OrdMap.fst(72,17-72,25)
                                  (FStar.OrdSet.equal @x0 @x2 @x7 @x10)))
                                ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(72,17-72,25)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType @x13 Prims.unit)
                                    ;; def=FStar.OrdSet.fsti(97,32-97,41); use=FStar.OrdMap.fst(72,17-72,25)
                                    (= @x7 @x10))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fst(68,45-73,4)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (HasType @x14 Prims.unit)
                                      ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(68,45-73,4)
                                      (Valid
                                       ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(68,45-73,4)
                                       (ApplyTT @x5 @x14)))
                                     :qid @query.11)))
                                  :qid @query.10))))
                              :qid @query.9))))
                          :qid @query.8)))
                       :qid @query.7)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdMap.eq_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.update (Universe Term Term Term Term Term Term) Term)
(declare-fun Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 (Term Universe Term Term Term Term Term) Term)
; Equation for FStar.OrdMap.update
;;; Fact-ids: Name FStar.OrdMap.update; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(42,4-42,10); use=FStar.OrdMap.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.OrdMap.Mk_map
      @u0
      @x1
      @x2
      @x3
      (FStar.OrdMap.insert @x1 @x3 @x4 (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x6))
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x1 @u0 @x2)
       (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x1 @u0 @x2 @x5 @x3 @x6 @x4))))
    :pattern ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.OrdMap.update))
  :named equation_FStar.OrdMap.update))
; interpretation_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519
;;; Fact-ids: Name FStar.OrdMap.update; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(44,37-44,80); use=FStar.OrdMap.fst(44,37-44,80)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x1 @u2 @x3 @x4 @x5 @x6 @x7) @x0)
     (let ((@lb8 (Prims.op_Equality @x1 @x0 @x7)))
      (ite
       (= @lb8 (BoxBool true))
       (FStar.Pervasives.Native.Some @u2 @x3 @x4)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u2) @x1) @x3) @x5)
         @x6)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x1 @u2 @x3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
  :named interpretation_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
; Lemma: FStar.OrdMap.eq_lemma
;;; Fact-ids: Name FStar.OrdMap.eq_lemma; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(57,33-57,46); use=FStar.OrdMap.fst(68,4-68,12)
      (Valid
       ;; def=FStar.OrdMap.fsti(57,33-57,46); use=FStar.OrdMap.fst(68,4-68,12)
       (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5)))
     ;; def=FStar.OrdMap.fsti(58,31-58,41); use=FStar.OrdMap.fst(68,4-68,12)
     (= @x4 @x5))
    :pattern ((FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.eq_lemma))
  :named lemma_FStar.OrdMap.eq_lemma))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.update; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(42,4-42,10); use=FStar.OrdMap.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6)
      (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.OrdMap.update))
  :named typing_FStar.OrdMap.update))
; typing_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519
;;; Fact-ids: Name FStar.OrdMap.update; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(44,37-44,80); use=FStar.OrdMap.fst(44,37-44,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_e54e657d9cf920efaf92a64fa6a2e519 @x0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
  :named typing_Tm_abs_e54e657d9cf920efaf92a64fa6a2e519))
(push) ;; push{1
; universe local constant
(declare-fun uu___202 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (x': k)
;   (y': v)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     ~(x == x') /\
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.equal (FStar.OrdMap.update x y (FStar.OrdMap.update x' y' m))
;           (FStar.OrdMap.update x' y' (FStar.OrdMap.update x y m)) ==>
;         p pure_result) ==>
;     (forall (b: FStar.OrdMap.ordmap k v f).
;         FStar.OrdMap.update x' y' (FStar.OrdMap.update x y m) == b ==>
;         (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;             b == FStar.OrdMap.Mk_map b b ==>
;             (forall (b: FStar.OrdMap.ordmap k v f).
;                 FStar.OrdMap.update x y (FStar.OrdMap.update x' y' m) == b ==>
;                 (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;                     b == FStar.OrdMap.Mk_map b b ==>
;                     FStar.FunctionalExtensionality.feq b b /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.FunctionalExtensionality.feq b b ==> p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let upd_order’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___202))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 @x0)
       (HasType @x6 @x1)
       (HasType @x7 (FStar.OrdMap.ordmap uu___202 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType @x8 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.OrdMap.fsti(63,34-63,44); use=FStar.OrdMap.fst(75,52-78,17)
          (not
           ;; def=FStar.OrdMap.fsti(63,34-63,44); use=FStar.OrdMap.fst(75,52-78,17)
           (= @x3 @x5))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(75,52-78,17)
          (forall ((@x9 Term))
           (! (implies
             (and
              (or label_1 (HasType @x9 Prims.unit))
              ;; def=FStar.OrdMap.fsti(64,32-65,87); use=FStar.OrdMap.fst(75,52-78,17)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(64,32-65,87); use=FStar.OrdMap.fst(75,52-78,17)
               (Valid
                ;; def=FStar.OrdMap.fsti(64,32-65,87); use=FStar.OrdMap.fst(75,52-78,17)
                (FStar.OrdMap.equal
                 uu___202
                 @x0
                 @x1
                 @x2
                 (FStar.OrdMap.update
                  uu___202
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  (FStar.OrdMap.update uu___202 @x0 @x1 @x2 @x5 @x6 @x7))
                 (FStar.OrdMap.update
                  uu___202
                  @x0
                  @x1
                  @x2
                  @x5
                  @x6
                  (FStar.OrdMap.update uu___202 @x0 @x1 @x2 @x3 @x4 @x7))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(75,52-78,17)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(75,52-78,17)
              (ApplyTT @x8 @x9)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(75,52-78,17)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(75,52-78,17)
               (ApplyTT @x8 @x9)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(75,52-78,17)
         (forall ((@x9 Term))
          (! (implies
            (and
             (HasType @x9 (FStar.OrdMap.ordmap uu___202 @x0 @x1 @x2))
             ;; def=FStar.OrdMap.fst(76,7-76,68); use=FStar.OrdMap.fst(76,7-76,68)
             (=
              (FStar.OrdMap.update
               uu___202
               @x0
               @x1
               @x2
               @x5
               @x6
               (FStar.OrdMap.update uu___202 @x0 @x1 @x2 @x3 @x4 @x7))
              @x9))
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(75,52-78,17)
            (forall ((@x10 Term))
             (! (implies
               (HasType @x10 (FStar.OrdSet.ordset @x0 @x2))
               ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(75,52-78,17)
               (forall ((@x11 Term))
                (! (implies
                  (and
                   (HasType @x11 (FStar.OrdMap.map_t uu___202 @x0 @x1 @x2 @x10))
                   ;; def=FStar.OrdMap.fst(76,7-76,19); use=FStar.OrdMap.fst(76,7-76,19)
                   (= @x9 (FStar.OrdMap.Mk_map uu___202 @x0 @x1 @x2 @x10 @x11)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(75,52-78,17)
                  (forall ((@x12 Term))
                   (! (implies
                     (and
                      (HasType @x12 (FStar.OrdMap.ordmap uu___202 @x0 @x1 @x2))
                      ;; def=FStar.OrdMap.fst(77,7-77,68); use=FStar.OrdMap.fst(77,7-77,68)
                      (=
                       (FStar.OrdMap.update
                        uu___202
                        @x0
                        @x1
                        @x2
                        @x3
                        @x4
                        (FStar.OrdMap.update uu___202 @x0 @x1 @x2 @x5 @x6 @x7))
                       @x12))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(75,52-78,17)
                     (forall ((@x13 Term))
                      (! (implies
                        (HasType @x13 (FStar.OrdSet.ordset @x0 @x2))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(75,52-78,17)
                        (forall ((@x14 Term))
                         (! (implies
                           (and
                            (HasType @x14 (FStar.OrdMap.map_t uu___202 @x0 @x1 @x2 @x13))
                            ;; def=FStar.OrdMap.fst(77,7-77,19); use=FStar.OrdMap.fst(77,7-77,19)
                            (= @x12 (FStar.OrdMap.Mk_map uu___202 @x0 @x1 @x2 @x13 @x14)))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.OrdMap.fst(78,2-78,5)
                           (and
                            ;; def=FStar.OrdMap.fst(78,6-78,17); use=FStar.OrdMap.fst(78,2-78,5)
                            (or
                             label_3
                             ;; def=FStar.OrdMap.fst(78,6-78,17); use=FStar.OrdMap.fst(78,2-78,5)
                             (Valid
                              ;; def=FStar.OrdMap.fst(78,6-78,17); use=FStar.OrdMap.fst(78,2-78,5)
                              (FStar.FunctionalExtensionality.feq
                               U_zero
                               uu___202
                               @x0
                               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___202 @x1)
                               @x11
                               @x14)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(78,2-78,5)
                            (forall ((@x15 Term))
                             (! (implies
                               (and
                                (HasType @x15 Prims.unit)
                                ;; def=FStar.OrdMap.fst(78,6-78,17); use=FStar.OrdMap.fst(78,2-78,5)
                                (Valid
                                 ;; def=FStar.OrdMap.fst(78,6-78,17); use=FStar.OrdMap.fst(78,2-78,5)
                                 (FStar.FunctionalExtensionality.feq
                                  U_zero
                                  uu___202
                                  @x0
                                  (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___202 @x1)
                                  @x11
                                  @x14)))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(78,2-78,5)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(78,2-78,5)
                                (ApplyTT @x8 @x15)))
                              :qid @query.9))))
                          :qid @query.8)))
                       :qid @query.7)))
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

; QUERY ID: (FStar.OrdMap.upd_order, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.upd_order
;;; Fact-ids: Name FStar.OrdMap.upd_order; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 @x2)
      (HasType @x8 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(63,34-63,44); use=FStar.OrdMap.fst(75,4-75,13)
      (not
       ;; def=FStar.OrdMap.fsti(63,34-63,44); use=FStar.OrdMap.fst(75,4-75,13)
       (= @x4 @x6)))
     ;; def=FStar.OrdMap.fsti(64,32-65,87); use=FStar.OrdMap.fst(75,4-75,13)
     (Valid
      ;; def=FStar.OrdMap.fsti(64,32-65,87); use=FStar.OrdMap.fst(75,4-75,13)
      (FStar.OrdMap.equal
       @u0
       @x1
       @x2
       @x3
       (FStar.OrdMap.update
        @u0
        @x1
        @x2
        @x3
        @x4
        @x5
        (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x6 @x7 @x8))
       (FStar.OrdMap.update
        @u0
        @x1
        @x2
        @x3
        @x6
        @x7
        (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x8)))))
    :pattern
     ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x6 @x7 @x8)))
    :qid lemma_FStar.OrdMap.upd_order))
  :named lemma_FStar.OrdMap.upd_order))
(push) ;; push{1
; universe local constant
(declare-fun uu___169 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (y': v)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.equal (FStar.OrdMap.update x y (FStar.OrdMap.update x y' m))
;           (FStar.OrdMap.update x y m) ==>
;         p pure_result) ==>
;     (forall (b: FStar.OrdMap.ordmap k v f).
;         FStar.OrdMap.update x y m == b ==>
;         (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;             b == FStar.OrdMap.Mk_map b b ==>
;             (forall (b: FStar.OrdMap.ordmap k v f).
;                 FStar.OrdMap.update x y (FStar.OrdMap.update x y' m) == b ==>
;                 (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;                     b == FStar.OrdMap.Mk_map b b ==>
;                     FStar.FunctionalExtensionality.feq b b /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.FunctionalExtensionality.feq b b ==> p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let upd_same_k’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___169))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 @x1)
       (HasType @x6 (FStar.OrdMap.ordmap uu___169 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(80,50-83,17)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.OrdMap.fsti(71,33-72,29); use=FStar.OrdMap.fst(80,50-83,17)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(71,33-72,29); use=FStar.OrdMap.fst(80,50-83,17)
               (Valid
                ;; def=FStar.OrdMap.fsti(71,33-72,29); use=FStar.OrdMap.fst(80,50-83,17)
                (FStar.OrdMap.equal
                 uu___169
                 @x0
                 @x1
                 @x2
                 (FStar.OrdMap.update
                  uu___169
                  @x0
                  @x1
                  @x2
                  @x3
                  @x4
                  (FStar.OrdMap.update uu___169 @x0 @x1 @x2 @x3 @x5 @x6))
                 (FStar.OrdMap.update uu___169 @x0 @x1 @x2 @x3 @x4 @x6)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(80,50-83,17)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(80,50-83,17)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(80,50-83,17)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(80,50-83,17)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(80,50-83,17)
         (forall ((@x8 Term))
          (! (implies
            (and
             (HasType @x8 (FStar.OrdMap.ordmap uu___169 @x0 @x1 @x2))
             ;; def=FStar.OrdMap.fst(81,7-81,44); use=FStar.OrdMap.fst(81,7-81,44)
             (= (FStar.OrdMap.update uu___169 @x0 @x1 @x2 @x3 @x4 @x6) @x8))
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(80,50-83,17)
            (forall ((@x9 Term))
             (! (implies
               (HasType @x9 (FStar.OrdSet.ordset @x0 @x2))
               ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(80,50-83,17)
               (forall ((@x10 Term))
                (! (implies
                  (and
                   (HasType @x10 (FStar.OrdMap.map_t uu___169 @x0 @x1 @x2 @x9))
                   ;; def=FStar.OrdMap.fst(81,7-81,19); use=FStar.OrdMap.fst(81,7-81,19)
                   (= @x8 (FStar.OrdMap.Mk_map uu___169 @x0 @x1 @x2 @x9 @x10)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(80,50-83,17)
                  (forall ((@x11 Term))
                   (! (implies
                     (and
                      (HasType @x11 (FStar.OrdMap.ordmap uu___169 @x0 @x1 @x2))
                      ;; def=FStar.OrdMap.fst(82,7-82,67); use=FStar.OrdMap.fst(82,7-82,67)
                      (=
                       (FStar.OrdMap.update
                        uu___169
                        @x0
                        @x1
                        @x2
                        @x3
                        @x4
                        (FStar.OrdMap.update uu___169 @x0 @x1 @x2 @x3 @x5 @x6))
                       @x11))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(80,50-83,17)
                     (forall ((@x12 Term))
                      (! (implies
                        (HasType @x12 (FStar.OrdSet.ordset @x0 @x2))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(80,50-83,17)
                        (forall ((@x13 Term))
                         (! (implies
                           (and
                            (HasType @x13 (FStar.OrdMap.map_t uu___169 @x0 @x1 @x2 @x12))
                            ;; def=FStar.OrdMap.fst(82,7-82,19); use=FStar.OrdMap.fst(82,7-82,19)
                            (= @x11 (FStar.OrdMap.Mk_map uu___169 @x0 @x1 @x2 @x12 @x13)))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.OrdMap.fst(83,2-83,5)
                           (and
                            ;; def=FStar.OrdMap.fst(83,6-83,17); use=FStar.OrdMap.fst(83,2-83,5)
                            (or
                             label_3
                             ;; def=FStar.OrdMap.fst(83,6-83,17); use=FStar.OrdMap.fst(83,2-83,5)
                             (Valid
                              ;; def=FStar.OrdMap.fst(83,6-83,17); use=FStar.OrdMap.fst(83,2-83,5)
                              (FStar.FunctionalExtensionality.feq
                               U_zero
                               uu___169
                               @x0
                               (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___169 @x1)
                               @x10
                               @x13)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(83,2-83,5)
                            (forall ((@x14 Term))
                             (! (implies
                               (and
                                (HasType @x14 Prims.unit)
                                ;; def=FStar.OrdMap.fst(83,6-83,17); use=FStar.OrdMap.fst(83,2-83,5)
                                (Valid
                                 ;; def=FStar.OrdMap.fst(83,6-83,17); use=FStar.OrdMap.fst(83,2-83,5)
                                 (FStar.FunctionalExtensionality.feq
                                  U_zero
                                  uu___169
                                  @x0
                                  (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___169 @x1)
                                  @x10
                                  @x13)))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(83,2-83,5)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(83,2-83,5)
                                (ApplyTT @x7 @x14)))
                              :qid @query.9))))
                          :qid @query.8)))
                       :qid @query.7)))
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

; QUERY ID: (FStar.OrdMap.upd_same_k, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.upd_same_k
;;; Fact-ids: Name FStar.OrdMap.upd_same_k; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x2)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(71,33-72,29); use=FStar.OrdMap.fst(80,4-80,14)
     (Valid
      ;; def=FStar.OrdMap.fsti(71,33-72,29); use=FStar.OrdMap.fst(80,4-80,14)
      (FStar.OrdMap.equal
       @u0
       @x1
       @x2
       @x3
       (FStar.OrdMap.update
        @u0
        @x1
        @x2
        @x3
        @x4
        @x5
        (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x6 @x7))
       (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))))
    :pattern
     ((FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x6 @x7)))
    :qid lemma_FStar.OrdMap.upd_same_k))
  :named lemma_FStar.OrdMap.upd_same_k))
(push) ;; push{1
; universe local constant
(declare-fun uu___143 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.select x (FStar.OrdMap.update x y m) == FStar.Pervasives.Native.Some y ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_upd1’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___143))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 (FStar.OrdMap.ordmap uu___143 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(85,46-85,48)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.OrdMap.fsti(76,48-77,81); use=FStar.OrdMap.fst(85,46-85,48)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(76,48-77,81); use=FStar.OrdMap.fst(85,46-85,48)
               (=
                (FStar.OrdMap.select
                 uu___143
                 @x0
                 @x1
                 @x2
                 @x3
                 (FStar.OrdMap.update uu___143 @x0 @x1 @x2 @x3 @x4 @x5))
                (FStar.Pervasives.Native.Some uu___143 @x1 @x4))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(85,46-85,48)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(85,46-85,48)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(85,46-85,48)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(85,46-85,48)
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

; QUERY ID: (FStar.OrdMap.sel_upd1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.sel_upd1
;;; Fact-ids: Name FStar.OrdMap.sel_upd1; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(76,48-77,81); use=FStar.OrdMap.fst(85,4-85,12)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6))
      (FStar.Pervasives.Native.Some @u0 @x2 @x5)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :qid lemma_FStar.OrdMap.sel_upd1))
  :named lemma_FStar.OrdMap.sel_upd1))
(push) ;; push{1
; universe local constant
(declare-fun uu___174 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (x': k)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(x == x') ==>
;           FStar.OrdMap.select x' (FStar.OrdMap.update x y m) == FStar.OrdMap.select x' m) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_upd2’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___174))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.OrdMap.ordmap uu___174 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(87,49-87,51)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              (implies
               ;; def=FStar.OrdMap.fsti(82,33-82,41); use=FStar.OrdMap.fst(87,49-87,51)
               (not
                ;; def=FStar.OrdMap.fsti(82,33-82,41); use=FStar.OrdMap.fst(87,49-87,51)
                (= @x3 @x5))
               ;; def=FStar.OrdMap.fsti(82,46-83,71); use=FStar.OrdMap.fst(87,49-87,51)
               (or
                label_2
                ;; def=FStar.OrdMap.fsti(82,46-83,71); use=FStar.OrdMap.fst(87,49-87,51)
                (=
                 (FStar.OrdMap.select
                  uu___174
                  @x0
                  @x1
                  @x2
                  @x5
                  (FStar.OrdMap.update uu___174 @x0 @x1 @x2 @x3 @x4 @x6))
                 (FStar.OrdMap.select uu___174 @x0 @x1 @x2 @x5 @x6)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(87,49-87,51)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(87,49-87,51)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(87,49-87,51)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(87,49-87,51)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.OrdMap.sel_upd2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.empty (Universe Term Term Term) Term)
(declare-fun Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 (Term Universe Term) Term)
; Equation for FStar.OrdMap.empty
;;; Fact-ids: Name FStar.OrdMap.empty; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(29,4-29,9); use=FStar.OrdMap.fst(29,4-29,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.OrdMap.empty @u0 @x1 @x2 @x3)
     (FStar.OrdMap.Mk_map
      @u0
      @x1
      @x2
      @x3
      (FStar.OrdSet.empty @x1 @x3)
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x1 @u0 @x2)
       (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x1 @u0 @x2))))
    :pattern ((FStar.OrdMap.empty @u0 @x1 @x2 @x3))
    :qid equation_FStar.OrdMap.empty))
  :named equation_FStar.OrdMap.empty))
; interpretation_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7
;;; Fact-ids: Name FStar.OrdMap.empty; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(31,31-31,35); use=FStar.OrdMap.fst(31,31-31,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x1 @u2 @x3) @x0)
     (FStar.Pervasives.Native.None @u2 @x3))
    :pattern ((ApplyTT (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
  :named interpretation_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.empty; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(29,4-29,9); use=FStar.OrdMap.fst(29,4-29,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1)))
     (HasType (FStar.OrdMap.empty @u0 @x1 @x2 @x3) (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.empty @u0 @x1 @x2 @x3))
    :qid typing_FStar.OrdMap.empty))
  :named typing_FStar.OrdMap.empty))
; typing_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7
;;; Fact-ids: Name FStar.OrdMap.empty; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(31,31-31,35); use=FStar.OrdMap.fst(31,31-31,35)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x0 @u1 @x2)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7 @x0 @u1 @x2))
    :qid typing_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
  :named typing_Tm_abs_1290756da7601de2e0afd1cc5e2ed1e7))
(push) ;; push{1
; universe local constant
(declare-fun uu___112 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (x: k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.select x FStar.OrdMap.empty == FStar.Pervasives.Native.None ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_empty’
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
       (HasType @x1 (Tm_type uu___112))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(89,43-89,45)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.OrdMap.fsti(88,33-88,77); use=FStar.OrdMap.fst(89,43-89,45)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(88,33-88,77); use=FStar.OrdMap.fst(89,43-89,45)
               (=
                (FStar.OrdMap.select
                 uu___112
                 @x0
                 @x1
                 @x2
                 @x3
                 (FStar.OrdMap.empty uu___112 @x0 @x1 @x2))
                (FStar.Pervasives.Native.None uu___112 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(89,43-89,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(89,43-89,45)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(89,43-89,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(89,43-89,45)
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

; QUERY ID: (FStar.OrdMap.sel_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.contains (Universe Term Term Term Term Term) Term)
; Equation for FStar.OrdMap.contains
;;; Fact-ids: Name FStar.OrdMap.contains; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(47,4-47,12); use=FStar.OrdMap.fst(47,4-47,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.OrdSet.mem @x1 @x3 @x4 (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x5)))
    :pattern ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.OrdMap.contains))
  :named equation_FStar.OrdMap.contains))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.contains; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(47,4-47,12); use=FStar.OrdMap.fst(47,4-47,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5) Prims.bool))
    :pattern ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.contains))
  :named typing_FStar.OrdMap.contains))
(push) ;; push{1
; universe local constant
(declare-fun uu___148 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (x: k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.contains x m = Some? (FStar.OrdMap.select x m) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_contains’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___148))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.OrdMap.ordmap uu___148 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(91,48-91,50)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdMap.fsti(93,36-93,89); use=FStar.OrdMap.fst(91,48-91,50)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(93,36-93,89); use=FStar.OrdMap.fst(91,48-91,50)
               (=
                (FStar.OrdMap.contains uu___148 @x0 @x1 @x2 @x3 @x4)
                (FStar.Pervasives.Native.uu___is_Some
                 uu___148
                 @x1
                 (FStar.OrdMap.select uu___148 @x0 @x1 @x2 @x3 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(91,48-91,50)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(91,48-91,50)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(91,48-91,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(91,48-91,50)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.OrdMap.sel_contains, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.sel_contains
;;; Fact-ids: Name FStar.OrdMap.sel_contains; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(93,36-93,89); use=FStar.OrdMap.fst(91,4-91,16)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5)
      (FStar.Pervasives.Native.uu___is_Some @u0 @x2 (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 @x5) (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.sel_contains))
  :named lemma_FStar.OrdMap.sel_contains))
; Lemma: FStar.OrdMap.sel_upd2
;;; Fact-ids: Name FStar.OrdMap.sel_upd2; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(82,33-82,41); use=FStar.OrdMap.fst(87,4-87,12)
      (not
       ;; def=FStar.OrdMap.fsti(82,33-82,41); use=FStar.OrdMap.fst(87,4-87,12)
       (= @x4 @x6)))
     ;; def=FStar.OrdMap.fsti(82,46-83,71); use=FStar.OrdMap.fst(87,4-87,12)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 @x7)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7)))
    :qid lemma_FStar.OrdMap.sel_upd2))
  :named lemma_FStar.OrdMap.sel_upd2))
(push) ;; push{1
; universe local constant
(declare-fun uu___168 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (x': k)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.contains x' (FStar.OrdMap.update x y m) =
;         (x = x' || FStar.OrdMap.contains x' m) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let contains_upd1’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___168))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.OrdMap.ordmap uu___168 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(93,54-93,56)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              ;; def=FStar.OrdMap.fsti(99,37-100,73); use=FStar.OrdMap.fst(93,54-93,56)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(99,37-100,73); use=FStar.OrdMap.fst(93,54-93,56)
               (=
                (FStar.OrdMap.contains
                 uu___168
                 @x0
                 @x1
                 @x2
                 @x5
                 (FStar.OrdMap.update uu___168 @x0 @x1 @x2 @x3 @x4 @x6))
                (Prims.op_BarBar
                 (Prims.op_Equality @x0 @x3 @x5)
                 (FStar.OrdMap.contains uu___168 @x0 @x1 @x2 @x5 @x6)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(93,54-93,56)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(93,54-93,56)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(93,54-93,56)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(93,54-93,56)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.OrdMap.contains_upd1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.contains_upd1
;;; Fact-ids: Name FStar.OrdMap.contains_upd1; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(99,37-100,73); use=FStar.OrdMap.fst(93,4-93,17)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))
      (Prims.op_BarBar
       (Prims.op_Equality @x1 @x4 @x6)
       (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 @x7))))
    :pattern
     ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7)))
    :qid lemma_FStar.OrdMap.contains_upd1))
  :named lemma_FStar.OrdMap.contains_upd1))
(push) ;; push{1
; universe local constant
(declare-fun uu___174 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (x': k)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(x == x') ==>
;           FStar.OrdMap.contains x' (FStar.OrdMap.update x y m) = FStar.OrdMap.contains x' m) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let contains_upd2’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___174))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.OrdMap.ordmap uu___174 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(95,54-95,56)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              (implies
               ;; def=FStar.OrdMap.fsti(106,38-106,46); use=FStar.OrdMap.fst(95,54-95,56)
               (not
                ;; def=FStar.OrdMap.fsti(106,38-106,46); use=FStar.OrdMap.fst(95,54-95,56)
                (= @x3 @x5))
               ;; def=FStar.OrdMap.fsti(106,51-107,77); use=FStar.OrdMap.fst(95,54-95,56)
               (or
                label_2
                ;; def=FStar.OrdMap.fsti(106,51-107,77); use=FStar.OrdMap.fst(95,54-95,56)
                (=
                 (FStar.OrdMap.contains
                  uu___174
                  @x0
                  @x1
                  @x2
                  @x5
                  (FStar.OrdMap.update uu___174 @x0 @x1 @x2 @x3 @x4 @x6))
                 (FStar.OrdMap.contains uu___174 @x0 @x1 @x2 @x5 @x6)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(95,54-95,56)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(95,54-95,56)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(95,54-95,56)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(95,54-95,56)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.OrdMap.contains_upd2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___105 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (x: k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Prims.op_Negation (FStar.OrdMap.contains x FStar.OrdMap.empty) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let contains_empty’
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
       (HasType @x1 (Tm_type uu___105))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(97,48-97,50)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              (or
               label_2
               (not
                (BoxBool_proj_0
                 (FStar.OrdMap.contains
                  uu___105
                  @x0
                  @x1
                  @x2
                  @x3
                  (FStar.OrdMap.empty uu___105 @x0 @x1 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(97,48-97,50)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(97,48-97,50)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(97,48-97,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(97,48-97,50)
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

; QUERY ID: (FStar.OrdMap.contains_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.remove (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_3214a56b775c26856ad7dece45331638 (Term Universe Term Term Term Term) Term)
; Equation for FStar.OrdMap.remove
;;; Fact-ids: Name FStar.OrdMap.remove; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(51,4-51,10); use=FStar.OrdMap.fst(51,4-51,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.OrdMap.Mk_map
      @u0
      @x1
      @x2
      @x3
      (FStar.OrdSet.remove @x1 @x3 @x4 (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x5))
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x1 @u0 @x2)
       (Tm_abs_3214a56b775c26856ad7dece45331638 @x1 @u0 @x2 @x3 @x5 @x4))))
    :pattern ((FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.OrdMap.remove))
  :named equation_FStar.OrdMap.remove))
; interpretation_Tm_abs_3214a56b775c26856ad7dece45331638
;;; Fact-ids: Name FStar.OrdMap.remove; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(53,33-53,74); use=FStar.OrdMap.fst(53,33-53,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_3214a56b775c26856ad7dece45331638 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (Prims.op_Equality @x1 @x0 @x6)))
      (ite
       (= @lb7 (BoxBool true))
       (FStar.Pervasives.Native.None @u2 @x3)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u2) @x1) @x3) @x4)
         @x5)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_3214a56b775c26856ad7dece45331638 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_3214a56b775c26856ad7dece45331638))
  :named interpretation_Tm_abs_3214a56b775c26856ad7dece45331638))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.remove; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(51,4-51,10); use=FStar.OrdMap.fst(51,4-51,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5) (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.remove))
  :named typing_FStar.OrdMap.remove))
; typing_Tm_abs_3214a56b775c26856ad7dece45331638
;;; Fact-ids: Name FStar.OrdMap.remove; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(53,33-53,74); use=FStar.OrdMap.fst(53,33-53,74)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_3214a56b775c26856ad7dece45331638 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_3214a56b775c26856ad7dece45331638 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_3214a56b775c26856ad7dece45331638))
  :named typing_Tm_abs_3214a56b775c26856ad7dece45331638))
(push) ;; push{1
; universe local constant
(declare-fun uu___163 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: k)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.contains x (FStar.OrdMap.remove y m) =
;         (FStar.OrdMap.contains x m && Prims.op_Negation (x = y)) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let contains_remove’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___163))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.OrdMap.ordmap uu___163 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(99,53-99,55)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.OrdMap.fsti(117,39-118,78); use=FStar.OrdMap.fst(99,53-99,55)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(117,39-118,78); use=FStar.OrdMap.fst(99,53-99,55)
               (=
                (FStar.OrdMap.contains
                 uu___163
                 @x0
                 @x1
                 @x2
                 @x3
                 (FStar.OrdMap.remove uu___163 @x0 @x1 @x2 @x4 @x5))
                (Prims.op_AmpAmp
                 (FStar.OrdMap.contains uu___163 @x0 @x1 @x2 @x3 @x5)
                 (Prims.op_Negation (Prims.op_Equality @x0 @x3 @x4))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(99,53-99,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(99,53-99,55)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(99,53-99,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(99,53-99,55)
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

; QUERY ID: (FStar.OrdMap.contains_remove, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.contains_remove
;;; Fact-ids: Name FStar.OrdMap.contains_remove; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(117,39-118,78); use=FStar.OrdMap.fst(99,4-99,19)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x5 @x6))
      (Prims.op_AmpAmp
       (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x6)
       (Prims.op_Negation (Prims.op_Equality @x1 @x4 @x5)))))
    :pattern
     ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x5 @x6)))
    :qid lemma_FStar.OrdMap.contains_remove))
  :named lemma_FStar.OrdMap.contains_remove))
(push) ;; push{1
; universe local constant
(declare-fun uu___123 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (x: k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     Prims.op_Negation (FStar.OrdMap.contains x m) /\
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.equal m (FStar.OrdMap.remove x m) ==> p pure_result) ==>
;     (forall (b: FStar.OrdMap.ordmap k v f).
;         m == b ==>
;         (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;             b == FStar.OrdMap.Mk_map b b ==>
;             (forall (b: FStar.OrdMap.ordmap k v f).
;                 FStar.OrdMap.remove x m == b ==>
;                 (forall (b: FStar.OrdMap.ordmap k v f).
;                     b == b ==>
;                     (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;                         b == FStar.OrdMap.Mk_map b b ==>
;                         FStar.FunctionalExtensionality.feq b b /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.FunctionalExtensionality.feq b b ==>
;                             (forall (any_result: Prims.unit). p any_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_remove’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___123))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.OrdMap.ordmap uu___123 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          (not (BoxBool_proj_0 (FStar.OrdMap.contains uu___123 @x0 @x1 @x2 @x3 @x4)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(101,44-106,4)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdMap.fsti(123,31-123,62); use=FStar.OrdMap.fst(101,44-106,4)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(123,31-123,62); use=FStar.OrdMap.fst(101,44-106,4)
               (Valid
                ;; def=FStar.OrdMap.fsti(123,31-123,62); use=FStar.OrdMap.fst(101,44-106,4)
                (FStar.OrdMap.equal
                 uu___123
                 @x0
                 @x1
                 @x2
                 @x4
                 (FStar.OrdMap.remove uu___123 @x0 @x1 @x2 @x3 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(101,44-106,4)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(101,44-106,4)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(101,44-106,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(101,44-106,4)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(101,44-106,4)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (FStar.OrdMap.ordmap uu___123 @x0 @x1 @x2))
             ;; def=FStar.OrdMap.fst(101,41-102,17); use=FStar.OrdMap.fst(102,7-102,22)
             (= @x4 @x6))
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(101,44-106,4)
            (forall ((@x7 Term))
             (! (implies
               (HasType @x7 (FStar.OrdSet.ordset @x0 @x2))
               ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(101,44-106,4)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (FStar.OrdMap.map_t uu___123 @x0 @x1 @x2 @x7))
                   ;; def=FStar.OrdMap.fst(102,7-102,17); use=FStar.OrdMap.fst(102,7-102,17)
                   (= @x6 (FStar.OrdMap.Mk_map uu___123 @x0 @x1 @x2 @x7 @x8)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(101,44-106,4)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 (FStar.OrdMap.ordmap uu___123 @x0 @x1 @x2))
                      ;; def=FStar.OrdMap.fst(103,6-103,30); use=FStar.OrdMap.fst(103,6-103,30)
                      (= (FStar.OrdMap.remove uu___123 @x0 @x1 @x2 @x3 @x4) @x9))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(101,44-106,4)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (FStar.OrdMap.ordmap uu___123 @x0 @x1 @x2))
                         ;; def=FStar.OrdMap.fst(103,6-104,19); use=FStar.OrdMap.fst(104,7-104,25)
                         (= @x9 @x10))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(101,44-106,4)
                        (forall ((@x11 Term))
                         (! (implies
                           (HasType @x11 (FStar.OrdSet.ordset @x0 @x2))
                           ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(101,44-106,4)
                           (forall ((@x12 Term))
                            (! (implies
                              (and
                               (HasType @x12 (FStar.OrdMap.map_t uu___123 @x0 @x1 @x2 @x11))
                               ;; def=FStar.OrdMap.fst(104,7-104,19); use=FStar.OrdMap.fst(104,7-104,19)
                               (= @x10 (FStar.OrdMap.Mk_map uu___123 @x0 @x1 @x2 @x11 @x12)))
                              ;; def=Prims.fst(409,29-409,97); use=FStar.OrdMap.fst(105,10-105,13)
                              (and
                               ;; def=FStar.OrdMap.fst(105,14-105,24); use=FStar.OrdMap.fst(105,10-105,13)
                               (or
                                label_3
                                ;; def=FStar.OrdMap.fst(105,14-105,24); use=FStar.OrdMap.fst(105,10-105,13)
                                (Valid
                                 ;; def=FStar.OrdMap.fst(105,14-105,24); use=FStar.OrdMap.fst(105,10-105,13)
                                 (FStar.FunctionalExtensionality.feq
                                  U_zero
                                  uu___123
                                  @x0
                                  (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___123 @x1)
                                  @x8
                                  @x12)))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(105,10-105,13)
                               (forall ((@x13 Term))
                                (! (implies
                                  (and
                                   (HasType @x13 Prims.unit)
                                   ;; def=FStar.OrdMap.fst(105,14-105,24); use=FStar.OrdMap.fst(105,10-105,13)
                                   (Valid
                                    ;; def=FStar.OrdMap.fst(105,14-105,24); use=FStar.OrdMap.fst(105,10-105,13)
                                    (FStar.FunctionalExtensionality.feq
                                     U_zero
                                     uu___123
                                     @x0
                                     (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x0 uu___123 @x1)
                                     @x8
                                     @x12)))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fst(101,44-106,4)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (HasType @x14 Prims.unit)
                                     ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(101,44-106,4)
                                     (Valid
                                      ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(101,44-106,4)
                                      (ApplyTT @x5 @x14)))
                                    :qid @query.11)))
                                 :qid @query.10))))
                             :qid @query.9)))
                          :qid @query.8)))
                       :qid @query.7)))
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

; QUERY ID: (FStar.OrdMap.eq_remove, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.choose (Universe Term Term Term Term) Term)
; Equation for FStar.OrdMap.choose
;;; Fact-ids: Name FStar.OrdMap.choose; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(56,4-56,10); use=FStar.OrdMap.fst(56,4-56,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)
     (let
       ((@lb5
         (FStar.OrdSet.choose @x1 @x3 (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4))))
      (ite
       (is-FStar.Pervasives.Native.None @lb5)
       (FStar.Pervasives.Native.None @u0 (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2))
       (ite
        (is-FStar.Pervasives.Native.Some @lb5)
        (FStar.Pervasives.Native.Some
         @u0
         (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          @u0
          @x1
          @x2
          (FStar.Pervasives.Native.Some_@v @lb5)
          (FStar.Pervasives.Native.__proj__Some__item__v
           @u0
           @x2
           (ApplyTT
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.OrdMap.__proj__Mk_map__item__m@tok @u0) @x1) @x2) @x3)
             @x4)
            (FStar.Pervasives.Native.Some_@v @lb5)))))
        Tm_unit))))
    :pattern ((FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.OrdMap.choose))
  :named equation_FStar.OrdMap.choose))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.choose; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(56,4-56,10); use=FStar.OrdMap.fst(56,4-56,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.option @u0 (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2))))
    :pattern ((FStar.OrdMap.choose @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.choose))
  :named typing_FStar.OrdMap.choose))
(push) ;; push{1
; universe local constant
(declare-fun uu___99 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         None? (FStar.OrdMap.choose FStar.OrdMap.empty) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let choose_empty’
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
       (HasType @x1 (Tm_type uu___99))
       (HasType @x2 (FStar.OrdSet.cmp @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(108,44-108,46)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.OrdMap.fsti(127,51-128,79); use=FStar.OrdMap.fst(108,44-108,46)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(127,51-128,79); use=FStar.OrdMap.fst(108,44-108,46)
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___99
                 (FStar.Pervasives.Native.tuple2 U_zero uu___99 @x0 @x1)
                 (FStar.OrdMap.choose uu___99 @x0 @x1 @x2 (FStar.OrdMap.empty uu___99 @x0 @x1 @x2))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(108,44-108,46)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(108,44-108,46)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(108,44-108,46)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(108,44-108,46)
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

; QUERY ID: (FStar.OrdMap.choose_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___98 () Universe)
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
 (! ;; def=FStar.OrdMap.fst(111,41-111,47); use=FStar.OrdMap.fst(111,25-111,30)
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
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (m: FStar.OrdMap.ordmap k v f)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) Prims.hasEq (FStar.OrdSet.ordset k f)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdMap.dom_empty_helper’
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
   ;; def=FStar.OrdMap.fst(110,8-113,65); use=FStar.OrdMap.fst(110,8-113,65)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___98))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdMap.ordmap uu___98 @x0 @x1 @x2))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(90,23-90,30); use=FStar.OrdMap.fst(112,43-112,46)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.OrdMap.fst(112,43-112,46)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.OrdMap.fst(112,43-112,46)
        (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x2)))))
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

; QUERY ID: (FStar.OrdMap.dom_empty_helper, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.dom (Universe Term Term Term Term) Term)
; Equation for FStar.OrdMap.dom
;;; Fact-ids: Name FStar.OrdMap.dom; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(49,4-49,7); use=FStar.OrdMap.fst(49,4-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.dom @u0 @x1 @x2 @x3 @x4)
     (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.OrdMap.dom @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.OrdMap.dom))
  :named equation_FStar.OrdMap.dom))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.dom; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(49,4-49,7); use=FStar.OrdMap.fst(49,4-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.dom @u0 @x1 @x2 @x3 @x4) (FStar.OrdSet.ordset @x1 @x3)))
    :pattern ((FStar.OrdMap.dom @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.dom))
  :named typing_FStar.OrdMap.dom))
(push) ;; push{1
; universe local constant
(declare-fun uu___98 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.OrdMap.dom m = FStar.OrdSet.empty ==> m == FStar.OrdMap.empty) ==> p pure_result) ==>
;     (forall (b: FStar.OrdMap.ordmap k v f).
;         m == b ==>
;         (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;             b == FStar.OrdMap.Mk_map b b ==>
;             Prims.hasEq (FStar.OrdSet.ordset k f) /\
;             (forall (return_val: Prims.eqtype).
;                 return_val == FStar.OrdSet.ordset k f ==>
;                 (forall (any_result: Prims.bool).
;                     b = FStar.OrdSet.empty == any_result ==>
;                     (forall (any_result: Prims.bool).
;                         Prims.op_Negation (b = FStar.OrdSet.empty) == any_result ==>
;                         (forall (k: Prims.pure_post Prims.unit).
;                             (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;                             (Prims.op_Negation (b = FStar.OrdSet.empty) == true ==>
;                               (forall (any_result: Prims.unit). k any_result)) /\
;                             (~(Prims.op_Negation (b = FStar.OrdSet.empty) = true) ==>
;                               (forall (b: Prims.bool).
;                                   Prims.op_Negation (b = FStar.OrdSet.empty) == b ==>
;                                   (forall (b: FStar.OrdMap.ordmap k v f).
;                                       FStar.OrdMap.empty == b ==>
;                                       (forall (b: FStar.OrdSet.ordset k f)
;                                           (b: FStar.OrdMap.map_t k v f b).
;                                           b == FStar.OrdMap.Mk_map b b ==>
;                                           FStar.FunctionalExtensionality.feq b b /\
;                                           (forall (pure_result: Prims.unit).
;                                               FStar.FunctionalExtensionality.feq b b ==>
;                                               k pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let dom_empty_helper’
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
       (HasType @x1 (Tm_type uu___98))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdMap.ordmap uu___98 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(114,49-119,18)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              (implies
               ;; def=FStar.OrdMap.fst(112,42-112,73); use=FStar.OrdMap.fst(114,49-119,18)
               (= (FStar.OrdMap.dom uu___98 @x0 @x1 @x2 @x3) (FStar.OrdSet.empty @x0 @x2))
               ;; def=FStar.OrdMap.fst(113,42-113,63); use=FStar.OrdMap.fst(114,49-119,18)
               (or
                label_2
                ;; def=FStar.OrdMap.fst(113,42-113,63); use=FStar.OrdMap.fst(114,49-119,18)
                (= @x3 (FStar.OrdMap.empty uu___98 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(114,49-119,18)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(114,49-119,18)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(114,49-119,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(114,49-119,18)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(114,49-119,18)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.OrdMap.ordmap uu___98 @x0 @x1 @x2))
             ;; def=FStar.OrdMap.fst(114,46-115,17); use=FStar.OrdMap.fst(115,7-115,22)
             (= @x3 @x5))
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(114,49-119,18)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 (FStar.OrdSet.ordset @x0 @x2))
               ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(114,49-119,18)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (FStar.OrdMap.map_t uu___98 @x0 @x1 @x2 @x6))
                   ;; def=FStar.OrdMap.fst(115,7-115,17); use=FStar.OrdMap.fst(115,7-115,17)
                   (= @x5 (FStar.OrdMap.Mk_map uu___98 @x0 @x1 @x2 @x6 @x7)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMap.fst(114,49-119,18)
                  (and
                   ;; def=Prims.fst(90,23-90,30); use=FStar.OrdMap.fst(116,11-116,12)
                   (or
                    label_3
                    ;; def=Prims.fst(90,23-90,30); use=FStar.OrdMap.fst(116,11-116,12)
                    (Valid
                     ;; def=Prims.fst(90,23-90,30); use=FStar.OrdMap.fst(116,11-116,12)
                     (Prims.hasEq U_zero (FStar.OrdSet.ordset @x0 @x2))))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.OrdMap.fst(114,49-119,18)
                   (forall ((@x8 Term))
                    (! (implies
                      (and
                       (HasType @x8 Prims.eqtype)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.OrdMap.fst(114,49-119,18)
                       (= @x8 (FStar.OrdSet.ordset @x0 @x2)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fst(114,49-119,18)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 Prims.bool)
                          ;; def=FStar.OrdMap.fst(114,49-119,18); use=FStar.OrdMap.fst(114,49-119,18)
                          (=
                           (Prims.op_Equality
                            (FStar.OrdSet.ordset @x0 @x2)
                            @x6
                            (FStar.OrdSet.empty @x0 @x2))
                           @x9))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fst(114,49-119,18)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 Prims.bool)
                             ;; def=FStar.OrdMap.fst(116,5-116,29); use=FStar.OrdMap.fst(116,5-116,29)
                             (=
                              (Prims.op_Negation
                               (Prims.op_Equality
                                (FStar.OrdSet.ordset @x0 @x2)
                                @x6
                                (FStar.OrdSet.empty @x0 @x2)))
                              @x10))
                            ;; def=Prims.fst(368,4-368,99); use=FStar.OrdMap.fst(114,49-119,18)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 (Prims.pure_post U_zero Prims.unit))
                                ;; def=Prims.fst(368,4-368,99); use=FStar.OrdMap.fst(114,49-119,18)
                                (forall ((@x12 Term))
                                 (! (implies
                                   ;; def=Prims.fst(368,75-368,81); use=FStar.OrdMap.fst(114,49-119,18)
                                   (Valid
                                    ;; def=Prims.fst(368,75-368,81); use=FStar.OrdMap.fst(114,49-119,18)
                                    (ApplyTT @x4 @x12))
                                   ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMap.fst(114,49-119,18)
                                   (Valid
                                    ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMap.fst(114,49-119,18)
                                    (ApplyTT @x11 @x12)))
                                  :weight 0
                                  :pattern ((ApplyTT @x11 @x12))
                                  :qid @query.10)))
                               ;; def=Prims.fst(355,2-355,39); use=FStar.OrdMap.fst(114,49-119,18)
                               (and
                                (implies
                                 ;; def=FStar.OrdMap.fst(116,5-116,29); use=FStar.OrdMap.fst(116,5-116,29)
                                 (=
                                  (Prims.op_Negation
                                   (Prims.op_Equality
                                    (FStar.OrdSet.ordset @x0 @x2)
                                    @x6
                                    (FStar.OrdSet.empty @x0 @x2)))
                                  (BoxBool true))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fst(114,49-119,18)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (HasType @x12 Prims.unit)
                                    ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(114,49-119,18)
                                    (Valid
                                     ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(114,49-119,18)
                                     (ApplyTT @x11 @x12)))
                                   :qid @query.11)))
                                (implies
                                 ;; def=Prims.fst(355,19-355,21); use=FStar.OrdMap.fst(114,49-119,18)
                                 (not
                                  ;; def=FStar.OrdMap.fst(116,5-116,29); use=FStar.OrdMap.fst(116,5-116,29)
                                  (=
                                   (Prims.op_Negation
                                    (Prims.op_Equality
                                     (FStar.OrdSet.ordset @x0 @x2)
                                     @x6
                                     (FStar.OrdSet.empty @x0 @x2)))
                                   (BoxBool true)))
                                 ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(114,49-119,18)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.bool)
                                     ;; def=FStar.OrdMap.fst(116,5-119,18); use=FStar.OrdMap.fst(116,5-119,18)
                                     (=
                                      (Prims.op_Negation
                                       (Prims.op_Equality
                                        (FStar.OrdSet.ordset @x0 @x2)
                                        @x6
                                        (FStar.OrdSet.empty @x0 @x2)))
                                      @x12))
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(114,49-119,18)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (and
                                        (HasType @x13 (FStar.OrdMap.ordmap uu___98 @x0 @x1 @x2))
                                        ;; def=FStar.OrdMap.fst(118,9-118,39); use=FStar.OrdMap.fst(118,9-118,39)
                                        (= (FStar.OrdMap.empty uu___98 @x0 @x1 @x2) @x13))
                                       ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(114,49-119,18)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (HasType @x14 (FStar.OrdSet.ordset @x0 @x2))
                                          ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(114,49-119,18)
                                          (forall ((@x15 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x15
                                               (FStar.OrdMap.map_t uu___98 @x0 @x1 @x2 @x14))
                                              ;; def=FStar.OrdMap.fst(118,9-118,21); use=FStar.OrdMap.fst(118,9-118,21)
                                              (=
                                               @x13
                                               (FStar.OrdMap.Mk_map uu___98 @x0 @x1 @x2 @x14 @x15)))
                                             ;; def=Prims.fst(409,29-409,97); use=FStar.OrdMap.fst(119,4-119,7)
                                             (and
                                              ;; def=FStar.OrdMap.fst(119,8-119,18); use=FStar.OrdMap.fst(119,4-119,7)
                                              (or
                                               label_4
                                               ;; def=FStar.OrdMap.fst(119,8-119,18); use=FStar.OrdMap.fst(119,4-119,7)
                                               (Valid
                                                ;; def=FStar.OrdMap.fst(119,8-119,18); use=FStar.OrdMap.fst(119,4-119,7)
                                                (FStar.FunctionalExtensionality.feq
                                                 U_zero
                                                 uu___98
                                                 @x0
                                                 (Tm_abs_2c9b638708af026ae072d3cfbb609207
                                                  @x0
                                                  uu___98
                                                  @x1)
                                                 @x7
                                                 @x15)))
                                              ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(119,4-119,7)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x16 Prims.unit)
                                                  ;; def=FStar.OrdMap.fst(119,8-119,18); use=FStar.OrdMap.fst(119,4-119,7)
                                                  (Valid
                                                   ;; def=FStar.OrdMap.fst(119,8-119,18); use=FStar.OrdMap.fst(119,4-119,7)
                                                   (FStar.FunctionalExtensionality.feq
                                                    U_zero
                                                    uu___98
                                                    @x0
                                                    (Tm_abs_2c9b638708af026ae072d3cfbb609207
                                                     @x0
                                                     uu___98
                                                     @x1)
                                                    @x7
                                                    @x15)))
                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(119,4-119,7)
                                                 (Valid
                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(119,4-119,7)
                                                  (ApplyTT @x11 @x16)))
                                                :qid @query.16))))
                                            :qid @query.15)))
                                         :qid @query.14)))
                                      :qid @query.13)))
                                   :qid @query.12)))))
                              :qid @query.9)))
                           :qid @query.8)))
                        :qid @query.7)))
                     :qid @query.6))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdMap.dom_empty_helper, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
; Lemma: FStar.OrdMap.choose_empty
;;; Fact-ids: Name FStar.OrdMap.choose_empty; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1)))
     ;; def=FStar.OrdMap.fsti(127,51-128,79); use=FStar.OrdMap.fst(108,4-108,16)
     (BoxBool_proj_0
      (FStar.Pervasives.Native.uu___is_None
       @u0
       (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)
       (FStar.OrdMap.choose @u0 @x1 @x2 @x3 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))))
    :pattern ((FStar.OrdMap.choose @u0 @x1 @x2 @x3 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdMap.choose_empty))
  :named lemma_FStar.OrdMap.choose_empty))
; Lemma: FStar.OrdMap.sel_empty
;;; Fact-ids: Name FStar.OrdMap.sel_empty; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1))
     ;; def=FStar.OrdMap.fsti(88,33-88,77); use=FStar.OrdMap.fst(89,4-89,13)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3))
      (FStar.Pervasives.Native.None @u0 @x2)))
    :pattern ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdMap.sel_empty))
  :named lemma_FStar.OrdMap.sel_empty))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___343 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_4f7651c89021ab760305a2cc40be9c33 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fsti(132,32-132,62); use=FStar.OrdMap.fsti(132,16-132,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_4f7651c89021ab760305a2cc40be9c33 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4f7651c89021ab760305a2cc40be9c33 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4f7651c89021ab760305a2cc40be9c33))
  :named refinement_kinding_Tm_refine_4f7651c89021ab760305a2cc40be9c33))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fsti(132,32-132,62); use=FStar.OrdMap.fsti(132,16-132,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4f7651c89021ab760305a2cc40be9c33 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.OrdMap.fsti(132,32-132,62); use=FStar.OrdMap.fsti(132,16-132,21)
      (not
       ;; def=FStar.OrdMap.fsti(132,35-132,61); use=FStar.OrdMap.fsti(132,16-132,21)
       (Valid
        ;; def=FStar.OrdMap.fsti(132,35-132,61); use=FStar.OrdMap.fsti(132,16-132,21)
        (FStar.OrdMap.equal @u2 @x3 @x4 @x5 @x6 (FStar.OrdMap.empty @u2 @x3 @x4 @x5))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_4f7651c89021ab760305a2cc40be9c33 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_4f7651c89021ab760305a2cc40be9c33))
  :named refinement_interpretation_Tm_refine_4f7651c89021ab760305a2cc40be9c33))
; haseq for Tm_refine_4f7651c89021ab760305a2cc40be9c33
;;; Fact-ids: 
(assert
 (! ;; def=FStar.OrdMap.fsti(132,32-132,62); use=FStar.OrdMap.fsti(132,16-132,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4f7651c89021ab760305a2cc40be9c33 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4f7651c89021ab760305a2cc40be9c33 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_4f7651c89021ab760305a2cc40be9c33))
  :named haseqTm_refine_4f7651c89021ab760305a2cc40be9c33))
(declare-fun Tm_refine_56b2653b0691c445e73c063047b9d840 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(134,61-134,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_56b2653b0691c445e73c063047b9d840 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_56b2653b0691c445e73c063047b9d840 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_56b2653b0691c445e73c063047b9d840))
  :named refinement_kinding_Tm_refine_56b2653b0691c445e73c063047b9d840))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(134,61-134,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56b2653b0691c445e73c063047b9d840 @u2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.option @u2 (FStar.Pervasives.Native.tuple2 U_zero @u2 @x3 @x4)))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(134,61-134,62)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (FStar.Pervasives.Native.tuple2 U_zero @u2 @x3 @x4)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_56b2653b0691c445e73c063047b9d840 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_56b2653b0691c445e73c063047b9d840))
  :named refinement_interpretation_Tm_refine_56b2653b0691c445e73c063047b9d840))
; haseq for Tm_refine_56b2653b0691c445e73c063047b9d840
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(134,61-134,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_56b2653b0691c445e73c063047b9d840 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       @u0
       (FStar.Pervasives.Native.option @u0 (FStar.Pervasives.Native.tuple2 U_zero @u0 @x1 @x2)))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_56b2653b0691c445e73c063047b9d840 @u0 @x1 @x2))))
    :qid haseqTm_refine_56b2653b0691c445e73c063047b9d840))
  :named haseqTm_refine_56b2653b0691c445e73c063047b9d840))


; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (m: FStar.OrdMap.ordmap k v f)
;   (_: Prims.squash (~(FStar.OrdMap.equal m FStar.OrdMap.empty))).
;   (* - Could not prove post-condition *)
;   (Some? (FStar.OrdMap.choose m) ==>
;     Some? (FStar.OrdMap.choose m) /\
;     (forall (return_val: _: FStar.Pervasives.Native.option (k & v) {Some? _}).
;         return_val == FStar.OrdMap.choose m ==>
;         (forall (any_result: k & v).
;             (FStar.OrdMap.choose m).v == any_result ==>
;             (forall (any_result: k).
;                 FStar.Pervasives.Native.fst (FStar.OrdMap.choose m).v == any_result ==>
;                 (forall (any_result: FStar.Pervasives.Native.option v).
;                     FStar.OrdMap.select (FStar.Pervasives.Native.fst (FStar.OrdMap.choose m).v) m ==
;                     any_result ==>
;                     Some? (FStar.OrdMap.choose m)))))) /\
;   (Some? (FStar.OrdMap.choose m) /\
;     FStar.OrdMap.select (FStar.Pervasives.Native.fst (FStar.OrdMap.choose m).v) m ==
;     FStar.Pervasives.Native.Some (FStar.Pervasives.Native.snd (FStar.OrdMap.choose m).v) ==>
;     Some? (FStar.OrdMap.choose m) /\
;     (forall (return_val: _: FStar.Pervasives.Native.option (k & v) {Some? _}).
;         return_val == FStar.OrdMap.choose m ==>
;         (forall (any_result: k & v).
;             (FStar.OrdMap.choose m).v == any_result ==>
;             (forall (any_result: k).
;                 FStar.Pervasives.Native.fst (FStar.OrdMap.choose m).v == any_result ==>
;                 Some? (FStar.OrdMap.choose m) /\
;                 (forall (return_val: _: FStar.Pervasives.Native.option (k & v) {Some? _}).
;                     return_val == FStar.OrdMap.choose m ==>
;                     (forall (any_result: k & v).
;                         (FStar.OrdMap.choose m).v == any_result ==>
;                         (forall (any_result: v).
;                             FStar.Pervasives.Native.snd (FStar.OrdMap.choose m).v == any_result ==>
;                             Some? (FStar.OrdMap.choose m))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdMap.choose_m’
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
   ;; def=FStar.OrdMap.fsti(131,0-139,44); use=FStar.OrdMap.fsti(131,0-139,44)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___343))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdMap.ordmap uu___343 @x0 @x1 @x2))
       (HasType @x4 (Tm_refine_4f7651c89021ab760305a2cc40be9c33 uu___343 @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMap.fsti(133,30-138,111)
      (and
       (implies
        ;; def=FStar.OrdMap.fsti(133,31-133,56); use=FStar.OrdMap.fsti(133,31-133,56)
        (BoxBool_proj_0
         (FStar.Pervasives.Native.uu___is_Some
          uu___343
          (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
          (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
        ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMap.fsti(133,31-135,74)
        (and
         ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(134,63-134,82)
         (or
          label_1
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(134,63-134,82)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            uu___343
            (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
            (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))))
         ;; def=Prims.fst(322,2-322,58); use=FStar.OrdMap.fsti(133,31-135,74)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_refine_56b2653b0691c445e73c063047b9d840 uu___343 @x0 @x1))
             ;; def=Prims.fst(322,26-322,41); use=FStar.OrdMap.fsti(133,31-135,74)
             (= @x5 (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fsti(133,31-135,74)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1))
                ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.OrdMap.fsti(133,31-135,74)
                (=
                 (FStar.Pervasives.Native.__proj__Some__item__v
                  uu___343
                  (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                  (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))
                 @x6))
               ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fsti(133,31-135,74)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 @x0)
                   ;; def=FStar.OrdMap.fsti(32,58-134,84); use=FStar.OrdMap.fsti(133,31-135,74)
                   (=
                    (FStar.Pervasives.Native.fst
                     U_zero
                     uu___343
                     @x0
                     @x1
                     (FStar.Pervasives.Native.__proj__Some__item__v
                      uu___343
                      (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                      (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                    @x7))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fsti(133,31-135,74)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (FStar.Pervasives.Native.option uu___343 @x1))
                      ;; def=Prims.fst(160,41-160,42); use=FStar.OrdMap.fsti(133,31-135,74)
                      (=
                       (FStar.OrdMap.select
                        uu___343
                        @x0
                        @x1
                        @x2
                        (FStar.Pervasives.Native.fst
                         U_zero
                         uu___343
                         @x0
                         @x1
                         (FStar.Pervasives.Native.__proj__Some__item__v
                          uu___343
                          (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                          (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                        @x3)
                       @x8))
                     ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(135,52-135,71)
                     (or
                      label_2
                      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(135,52-135,71)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_Some
                        uu___343
                        (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                        (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))))
                    :qid @query.4)))
                 :qid @query.3)))
              :qid @query.2)))
           :qid @query.1))))
       (implies
        ;; def=FStar.OrdMap.fsti(133,31-135,74); use=FStar.OrdMap.fsti(133,31-135,74)
        (and
         ;; def=FStar.OrdMap.fsti(133,31-133,56); use=FStar.OrdMap.fsti(133,31-133,56)
         (BoxBool_proj_0
          (FStar.Pervasives.Native.uu___is_Some
           uu___343
           (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
           (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
         ;; def=FStar.OrdMap.fsti(134,32-135,74); use=FStar.OrdMap.fsti(134,32-135,74)
         (=
          (FStar.OrdMap.select
           uu___343
           @x0
           @x1
           @x2
           (FStar.Pervasives.Native.fst
            U_zero
            uu___343
            @x0
            @x1
            (FStar.Pervasives.Native.__proj__Some__item__v
             uu___343
             (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
             (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
           @x3)
          (FStar.Pervasives.Native.Some
           uu___343
           @x1
           (FStar.Pervasives.Native.snd
            U_zero
            uu___343
            @x0
            @x1
            (FStar.Pervasives.Native.__proj__Some__item__v
             uu___343
             (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
             (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))))))
        ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMap.fsti(133,30-138,111)
        (and
         ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(136,72-136,91)
         (or
          label_3
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(136,72-136,91)
          (BoxBool_proj_0
           (FStar.Pervasives.Native.uu___is_Some
            uu___343
            (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
            (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))))
         ;; def=Prims.fst(322,2-322,58); use=FStar.OrdMap.fsti(133,30-138,111)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_refine_56b2653b0691c445e73c063047b9d840 uu___343 @x0 @x1))
             ;; def=Prims.fst(322,26-322,41); use=FStar.OrdMap.fsti(133,30-138,111)
             (= @x5 (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
            ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fsti(133,30-138,111)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1))
                ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.OrdMap.fsti(133,30-138,111)
                (=
                 (FStar.Pervasives.Native.__proj__Some__item__v
                  uu___343
                  (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                  (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))
                 @x6))
               ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fsti(133,30-138,111)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 @x0)
                   ;; def=FStar.OrdMap.fsti(133,30-138,111); use=FStar.OrdMap.fsti(133,30-138,111)
                   (=
                    (FStar.Pervasives.Native.fst
                     U_zero
                     uu___343
                     @x0
                     @x1
                     (FStar.Pervasives.Native.__proj__Some__item__v
                      uu___343
                      (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                      (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                    @x7))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMap.fsti(133,30-138,111)
                  (and
                   ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(137,67-137,86)
                   (or
                    label_4
                    ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(137,67-137,86)
                    (BoxBool_proj_0
                     (FStar.Pervasives.Native.uu___is_Some
                      uu___343
                      (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                      (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.OrdMap.fsti(133,30-138,111)
                   (forall ((@x8 Term))
                    (! (implies
                      (and
                       (HasType @x8 (Tm_refine_56b2653b0691c445e73c063047b9d840 uu___343 @x0 @x1))
                       ;; def=Prims.fst(322,26-322,41); use=FStar.OrdMap.fsti(133,30-138,111)
                       (= @x8 (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fsti(133,30-138,111)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1))
                          ;; def=FStar.Pervasives.Native.fst(58,9-58,10); use=FStar.OrdMap.fsti(133,30-138,111)
                          (=
                           (FStar.Pervasives.Native.__proj__Some__item__v
                            uu___343
                            (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                            (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))
                           @x9))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fsti(133,30-138,111)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 @x1)
                             ;; def=FStar.OrdMap.fsti(133,30-138,111); use=FStar.OrdMap.fsti(133,30-138,111)
                             (=
                              (FStar.Pervasives.Native.snd
                               U_zero
                               uu___343
                               @x0
                               @x1
                               (FStar.Pervasives.Native.__proj__Some__item__v
                                uu___343
                                (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                                (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                              @x10))
                            ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(138,84-138,103)
                            (or
                             label_5
                             ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(138,84-138,103)
                             (BoxBool_proj_0
                              (FStar.Pervasives.Native.uu___is_Some
                               uu___343
                               (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                               (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))))
                           :qid @query.10)))
                        :qid @query.9)))
                     :qid @query.8))))
                 :qid @query.7)))
              :qid @query.6)))
           :qid @query.5))))))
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

; QUERY ID: (FStar.OrdMap.choose_m, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.contains_empty
;;; Fact-ids: Name FStar.OrdMap.contains_empty; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1))
     (not
      (BoxBool_proj_0
       (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))))
    :pattern ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.empty @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.OrdMap.contains_empty))
  :named lemma_FStar.OrdMap.contains_empty))
; Lemma: FStar.OrdMap.contains_upd2
;;; Fact-ids: Name FStar.OrdMap.contains_upd2; Namespace FStar.OrdMap
(assert
 (! (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x2)
      (HasType @x6 @x1)
      (HasType @x7 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(106,38-106,46); use=FStar.OrdMap.fst(95,4-95,17)
      (not
       ;; def=FStar.OrdMap.fsti(106,38-106,46); use=FStar.OrdMap.fst(95,4-95,17)
       (= @x4 @x6)))
     ;; def=FStar.OrdMap.fsti(106,51-107,77); use=FStar.OrdMap.fst(95,4-95,17)
     (=
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7))
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 @x7)))
    :pattern
     ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.update @u0 @x1 @x2 @x3 @x4 @x5 @x7)))
    :qid lemma_FStar.OrdMap.contains_upd2))
  :named lemma_FStar.OrdMap.contains_upd2))
; Lemma: FStar.OrdMap.eq_remove
;;; Fact-ids: Name FStar.OrdMap.eq_remove; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      (not (BoxBool_proj_0 (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x4 @x5))))
     ;; def=FStar.OrdMap.fsti(123,31-123,62); use=FStar.OrdMap.fst(101,4-101,13)
     (Valid
      ;; def=FStar.OrdMap.fsti(123,31-123,62); use=FStar.OrdMap.fst(101,4-101,13)
      (FStar.OrdMap.equal @u0 @x1 @x2 @x3 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern ((FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.OrdMap.eq_remove))
  :named lemma_FStar.OrdMap.eq_remove))
(push) ;; push{1
; universe local constant
(declare-fun uu___343 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     ~(FStar.OrdMap.equal m FStar.OrdMap.empty) /\
;     (forall (pure_result: Prims.unit).
;         Some? (FStar.OrdMap.choose m) /\
;         FStar.OrdMap.select (FStar.Pervasives.Native.fst (FStar.OrdMap.choose m).v) m ==
;         FStar.Pervasives.Native.Some (FStar.Pervasives.Native.snd (FStar.OrdMap.choose m).v) /\
;         FStar.OrdMap.equal m
;           (FStar.OrdMap.update (FStar.Pervasives.Native.fst (FStar.OrdMap.choose m).v)
;               (FStar.Pervasives.Native.snd (FStar.OrdMap.choose m).v)
;               (FStar.OrdMap.remove (FStar.Pervasives.Native.fst (FStar.OrdMap.choose m).v) m)) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (FStar.OrdMap.dom m = FStar.OrdSet.empty ==> m == FStar.OrdMap.empty) ==>
;         (forall (b: FStar.Pervasives.Native.option (k & v)).
;             FStar.OrdMap.choose m == b ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;                 (~(None? b) /\ ~(Some? b) ==> Prims.l_False) /\
;                 (b == FStar.Pervasives.Native.None ==>
;                   (forall (any_result: Prims.unit). k any_result)) /\
;                 (~(None? b) ==>
;                   (forall (b: k) (b: v).
;                       b == FStar.Pervasives.Native.Some (b, b) ==>
;                       (forall (b: FStar.OrdMap.ordmap k v f).
;                           FStar.OrdMap.remove b m == b ==>
;                           (forall (b: FStar.OrdMap.ordmap k v f).
;                               b == b ==>
;                               (forall (b: FStar.OrdSet.ordset k f) (b: FStar.OrdMap.map_t k v f b).
;                                   b == FStar.OrdMap.Mk_map b b ==>
;                                   (forall (b: FStar.OrdMap.ordmap k v f).
;                                       FStar.OrdMap.update b b b == b ==>
;                                       (forall (b: FStar.OrdSet.ordset k f)
;                                           (b: FStar.OrdMap.map_t k v f b).
;                                           b == FStar.OrdMap.Mk_map b b ==>
;                                           FStar.FunctionalExtensionality.feq m.m b /\
;                                           (forall (pure_result: Prims.unit).
;                                               FStar.FunctionalExtensionality.feq m.m b ==>
;                                               k pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let choose_m’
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
       (HasType @x1 (Tm_type uu___343))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdMap.ordmap uu___343 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.OrdMap.fsti(132,32-132,62); use=FStar.OrdMap.fst(122,2-130,33)
          (not
           ;; def=FStar.OrdMap.fsti(132,35-132,61); use=FStar.OrdMap.fst(122,2-130,33)
           (Valid
            ;; def=FStar.OrdMap.fsti(132,35-132,61); use=FStar.OrdMap.fst(122,2-130,33)
            (FStar.OrdMap.equal uu___343 @x0 @x1 @x2 @x3 (FStar.OrdMap.empty uu___343 @x0 @x1 @x2))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(122,2-130,33)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.OrdMap.fsti(133,31-133,56); use=FStar.OrdMap.fst(122,2-130,33)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(133,31-133,56); use=FStar.OrdMap.fst(122,2-130,33)
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___343
                 (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                 (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))))
              ;; def=FStar.OrdMap.fsti(134,32-135,74); use=FStar.OrdMap.fst(122,2-130,33)
              (or
               label_3
               ;; def=FStar.OrdMap.fsti(134,32-135,74); use=FStar.OrdMap.fst(122,2-130,33)
               (=
                (FStar.OrdMap.select
                 uu___343
                 @x0
                 @x1
                 @x2
                 (FStar.Pervasives.Native.fst
                  U_zero
                  uu___343
                  @x0
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___343
                   (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                   (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                 @x3)
                (FStar.Pervasives.Native.Some
                 uu___343
                 @x1
                 (FStar.Pervasives.Native.snd
                  U_zero
                  uu___343
                  @x0
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___343
                   (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                   (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3))))))
              ;; def=FStar.OrdMap.fsti(136,32-138,110); use=FStar.OrdMap.fst(122,2-130,33)
              (or
               label_4
               ;; def=FStar.OrdMap.fsti(136,32-138,110); use=FStar.OrdMap.fst(122,2-130,33)
               (Valid
                ;; def=FStar.OrdMap.fsti(136,32-138,110); use=FStar.OrdMap.fst(122,2-130,33)
                (FStar.OrdMap.equal
                 uu___343
                 @x0
                 @x1
                 @x2
                 @x3
                 (FStar.OrdMap.update
                  uu___343
                  @x0
                  @x1
                  @x2
                  (FStar.Pervasives.Native.fst
                   U_zero
                   uu___343
                   @x0
                   @x1
                   (FStar.Pervasives.Native.__proj__Some__item__v
                    uu___343
                    (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                    (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                  (FStar.Pervasives.Native.snd
                   U_zero
                   uu___343
                   @x0
                   @x1
                   (FStar.Pervasives.Native.__proj__Some__item__v
                    uu___343
                    (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                    (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                  (FStar.OrdMap.remove
                   uu___343
                   @x0
                   @x1
                   @x2
                   (FStar.Pervasives.Native.fst
                    U_zero
                    uu___343
                    @x0
                    @x1
                    (FStar.Pervasives.Native.__proj__Some__item__v
                     uu___343
                     (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                     (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3)))
                   @x3))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(122,2-130,33)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(122,2-130,33)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(122,2-130,33)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(122,2-130,33)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(122,2-122,18)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.OrdMap.fst(112,41-113,64); use=FStar.OrdMap.fst(122,2-122,18)
             (implies
              ;; def=FStar.OrdMap.fst(112,42-112,73); use=FStar.OrdMap.fst(122,2-122,18)
              (= (FStar.OrdMap.dom uu___343 @x0 @x1 @x2 @x3) (FStar.OrdSet.empty @x0 @x2))
              ;; def=FStar.OrdMap.fst(113,42-113,63); use=FStar.OrdMap.fst(122,2-122,18)
              (= @x3 (FStar.OrdMap.empty uu___343 @x0 @x1 @x2))))
            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType
                 @x6
                 (FStar.Pervasives.Native.option
                  uu___343
                  (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)))
                ;; def=FStar.OrdMap.fst(123,6-123,27); use=FStar.OrdMap.fst(123,6-123,27)
                (= (FStar.OrdMap.choose uu___343 @x0 @x1 @x2 @x3) @x6))
               ;; def=Prims.fst(368,4-368,99); use=FStar.OrdMap.fst(122,2-130,33)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.OrdMap.fst(122,2-130,33)
                   (forall ((@x8 Term))
                    (! (implies
                      ;; def=Prims.fst(368,75-368,81); use=FStar.OrdMap.fst(122,2-130,33)
                      (Valid
                       ;; def=Prims.fst(368,75-368,81); use=FStar.OrdMap.fst(122,2-130,33)
                       (ApplyTT @x4 @x8))
                      ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMap.fst(122,2-130,33)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.OrdMap.fst(122,2-130,33)
                       (ApplyTT @x7 @x8)))
                     :weight 0
                     :pattern ((ApplyTT @x7 @x8))
                     :qid @query.6)))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.OrdMap.fst(122,2-130,33)
                  (and
                   (implies
                    ;; def=FStar.OrdMap.fst(123,6-123,7); use=FStar.OrdMap.fst(124,8-124,9)
                    (and
                     ;; def=FStar.OrdMap.fst(123,6-123,7); use=FStar.OrdMap.fst(124,8-124,9)
                     (not
                      ;; def=FStar.OrdMap.fst(123,6-123,7); use=FStar.OrdMap.fst(124,8-124,9)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_None
                        uu___343
                        (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                        @x6)))
                     ;; def=FStar.OrdMap.fst(123,6-123,7); use=FStar.OrdMap.fst(124,8-124,9)
                     (not
                      ;; def=FStar.OrdMap.fst(123,6-123,7); use=FStar.OrdMap.fst(124,8-124,9)
                      (BoxBool_proj_0
                       (FStar.Pervasives.Native.uu___is_Some
                        uu___343
                        (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                        @x6))))
                    label_5)
                   (implies
                    ;; def=FStar.OrdMap.fst(123,6-125,10); use=FStar.OrdMap.fst(124,8-125,10)
                    (=
                     @x6
                     (FStar.Pervasives.Native.None
                      uu___343
                      (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.OrdMap.fst(122,2-130,33)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(122,2-130,33)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.OrdMap.fst(122,2-130,33)
                        (ApplyTT @x7 @x8)))
                      :qid @query.7)))
                   (implies
                    ;; def=Prims.fst(355,19-355,21); use=FStar.OrdMap.fst(122,2-130,33)
                    (not
                     ;; def=FStar.OrdMap.fst(123,6-123,7); use=FStar.OrdMap.fst(124,8-124,9)
                     (BoxBool_proj_0
                      (FStar.Pervasives.Native.uu___is_None
                       uu___343
                       (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                       @x6)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 @x1)
                           ;; def=FStar.OrdMap.fst(123,6-126,17); use=FStar.OrdMap.fst(124,8-126,17)
                           (=
                            @x6
                            (FStar.Pervasives.Native.Some
                             uu___343
                             (FStar.Pervasives.Native.tuple2 U_zero uu___343 @x0 @x1)
                             (FStar.Pervasives.Native.Mktuple2 U_zero uu___343 @x0 @x1 @x8 @x9))))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType @x10 (FStar.OrdMap.ordmap uu___343 @x0 @x1 @x2))
                              ;; def=FStar.OrdMap.fst(127,10-127,34); use=FStar.OrdMap.fst(127,10-127,34)
                              (= (FStar.OrdMap.remove uu___343 @x0 @x1 @x2 @x8 @x3) @x10))
                             ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 (FStar.OrdMap.ordmap uu___343 @x0 @x1 @x2))
                                 ;; def=FStar.OrdMap.fst(127,10-128,23); use=FStar.OrdMap.fst(128,11-128,29)
                                 (= @x10 @x11))
                                ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                                (forall ((@x12 Term))
                                 (! (implies
                                   (HasType @x12 (FStar.OrdSet.ordset @x0 @x2))
                                   ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType @x13 (FStar.OrdMap.map_t uu___343 @x0 @x1 @x2 @x12))
                                       ;; def=FStar.OrdMap.fst(128,11-128,23); use=FStar.OrdMap.fst(128,11-128,23)
                                       (= @x11 (FStar.OrdMap.Mk_map uu___343 @x0 @x1 @x2 @x12 @x13)))
                                      ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                                      (forall ((@x14 Term))
                                       (! (implies
                                         (and
                                          (HasType @x14 (FStar.OrdMap.ordmap uu___343 @x0 @x1 @x2))
                                          ;; def=FStar.OrdMap.fst(129,11-129,51); use=FStar.OrdMap.fst(129,11-129,51)
                                          (=
                                           (FStar.OrdMap.update uu___343 @x0 @x1 @x2 @x8 @x9 @x10)
                                           @x14))
                                         ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (HasType @x15 (FStar.OrdSet.ordset @x0 @x2))
                                            ;; def=Prims.fst(381,28-381,49); use=FStar.OrdMap.fst(122,2-130,33)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x16
                                                 (FStar.OrdMap.map_t uu___343 @x0 @x1 @x2 @x15))
                                                ;; def=FStar.OrdMap.fst(129,11-129,25); use=FStar.OrdMap.fst(129,11-129,25)
                                                (=
                                                 @x14
                                                 (FStar.OrdMap.Mk_map uu___343 @x0 @x1 @x2 @x15 @x16)))
                                               ;; def=Prims.fst(409,29-409,97); use=FStar.OrdMap.fst(130,6-130,9)
                                               (and
                                                ;; def=FStar.OrdMap.fst(130,10-130,33); use=FStar.OrdMap.fst(130,6-130,9)
                                                (or
                                                 label_6
                                                 ;; def=FStar.OrdMap.fst(130,10-130,33); use=FStar.OrdMap.fst(130,6-130,9)
                                                 (Valid
                                                  ;; def=FStar.OrdMap.fst(130,10-130,33); use=FStar.OrdMap.fst(130,6-130,9)
                                                  (FStar.FunctionalExtensionality.feq
                                                   U_zero
                                                   uu___343
                                                   @x0
                                                   (Tm_abs_2c9b638708af026ae072d3cfbb609207
                                                    @x0
                                                    uu___343
                                                    @x1)
                                                   (FStar.OrdMap.__proj__Mk_map__item__m
                                                    uu___343
                                                    @x0
                                                    @x1
                                                    @x2
                                                    @x3)
                                                   @x16)))
                                                ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(130,6-130,9)
                                                (forall ((@x17 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x17 Prims.unit)
                                                    ;; def=FStar.OrdMap.fst(130,10-130,33); use=FStar.OrdMap.fst(130,6-130,9)
                                                    (Valid
                                                     ;; def=FStar.OrdMap.fst(130,10-130,33); use=FStar.OrdMap.fst(130,6-130,9)
                                                     (FStar.FunctionalExtensionality.feq
                                                      U_zero
                                                      uu___343
                                                      @x0
                                                      (Tm_abs_2c9b638708af026ae072d3cfbb609207
                                                       @x0
                                                       uu___343
                                                       @x1)
                                                      (FStar.OrdMap.__proj__Mk_map__item__m
                                                       uu___343
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      @x16)))
                                                   ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(130,6-130,9)
                                                   (Valid
                                                    ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(130,6-130,9)
                                                    (ApplyTT @x7 @x17)))
                                                  :qid @query.17))))
                                              :qid @query.16)))
                                           :qid @query.15)))
                                        :qid @query.14)))
                                     :qid @query.13)))
                                  :qid @query.12)))
                               :qid @query.11)))
                            :qid @query.10)))
                         :qid @query.9)))
                      :qid @query.8)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdMap.choose_m, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.size (Universe Term Term Term Term) Term)
(declare-fun FStar.OrdSet.size (Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Equation for FStar.OrdMap.size
;;; Fact-ids: Name FStar.OrdMap.size; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(61,4-61,8); use=FStar.OrdMap.fst(61,4-61,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.OrdMap.size @u0 @x1 @x2 @x3 @x4)
     (FStar.OrdSet.size @x1 @x3 (FStar.OrdMap.__proj__Mk_map__item__d @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.OrdMap.size @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.OrdMap.size))
  :named equation_FStar.OrdMap.size))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.size; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(61,4-61,8); use=FStar.OrdMap.fst(61,4-61,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     (HasType (FStar.OrdMap.size @u0 @x1 @x2 @x3 @x4) Prims.nat))
    :pattern ((FStar.OrdMap.size @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.OrdMap.size))
  :named typing_FStar.OrdMap.size))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(declare-fun uu___100 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.OrdMap.size FStar.OrdMap.empty = 0 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let size_empty’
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
       (HasType @x1 (Tm_type uu___100))
       (HasType @x2 (FStar.OrdSet.cmp @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(132,42-132,44)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.OrdMap.fsti(143,34-143,70); use=FStar.OrdMap.fst(132,42-132,44)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(143,34-143,70); use=FStar.OrdMap.fst(132,42-132,44)
               (=
                (FStar.OrdMap.size uu___100 @x0 @x1 @x2 (FStar.OrdMap.empty uu___100 @x0 @x1 @x2))
                (BoxInt 0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(132,42-132,44)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(132,42-132,44)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(132,42-132,44)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(132,42-132,44)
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

; QUERY ID: (FStar.OrdMap.size_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Addition (Term Term) Term)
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___165 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (y: k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.OrdMap.contains y m /\
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.size m = FStar.OrdMap.size (FStar.OrdMap.remove y m) + 1 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let size_remove’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___165))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.OrdMap.ordmap uu___165 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.OrdMap.fsti(147,35-147,58); use=FStar.OrdMap.fst(134,47-134,49)
          (BoxBool_proj_0 (FStar.OrdMap.contains uu___165 @x0 @x1 @x2 @x3 @x4))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(134,47-134,49)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdMap.fsti(148,34-148,93); use=FStar.OrdMap.fst(134,47-134,49)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(148,34-148,93); use=FStar.OrdMap.fst(134,47-134,49)
               (=
                (FStar.OrdMap.size uu___165 @x0 @x1 @x2 @x4)
                (Prims.op_Addition
                 (FStar.OrdMap.size
                  uu___165
                  @x0
                  @x1
                  @x2
                  (FStar.OrdMap.remove uu___165 @x0 @x1 @x2 @x3 @x4))
                 (BoxInt 1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(134,47-134,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(134,47-134,49)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(134,47-134,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(134,47-134,49)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.OrdMap.size_remove, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___138 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (x: k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.OrdMap.contains x m <==> FStar.OrdSet.mem x (FStar.OrdMap.dom m)) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let dom_lemma’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___138))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.OrdMap.ordmap uu___138 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(136,45-136,47)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdMap.fsti(153,33-154,70); use=FStar.OrdMap.fst(136,45-136,47)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(153,33-154,70); use=FStar.OrdMap.fst(136,45-136,47)
               (iff
                ;; def=FStar.OrdMap.fsti(153,34-153,55); use=FStar.OrdMap.fst(136,45-136,47)
                (BoxBool_proj_0 (FStar.OrdMap.contains uu___138 @x0 @x1 @x2 @x3 @x4))
                ;; def=FStar.OrdMap.fsti(154,34-154,69); use=FStar.OrdMap.fst(136,45-136,47)
                (BoxBool_proj_0
                 (FStar.OrdSet.mem @x0 @x2 @x3 (FStar.OrdMap.dom uu___138 @x0 @x1 @x2 @x4))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(136,45-136,47)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(136,45-136,47)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(136,45-136,47)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(136,45-136,47)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.OrdMap.dom_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.OrdMap.const_on (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_447503815cb20a7d83c00b67478d71ad (Term Universe Term Term Term Term) Term)
; Equation for FStar.OrdMap.const_on
;;; Fact-ids: Name FStar.OrdMap.const_on; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(34,4-34,12); use=FStar.OrdMap.fst(34,4-34,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.OrdMap.const_on @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.OrdMap.Mk_map
      @u0
      @x1
      @x2
      @x3
      @x4
      (FStar.FunctionalExtensionality.on_domain
       U_zero
       @u0
       @x1
       (Tm_abs_2c9b638708af026ae072d3cfbb609207 @x1 @u0 @x2)
       (Tm_abs_447503815cb20a7d83c00b67478d71ad @x1 @u0 @x2 @x5 @x3 @x4))))
    :pattern ((FStar.OrdMap.const_on @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.OrdMap.const_on))
  :named equation_FStar.OrdMap.const_on))
; interpretation_Tm_abs_447503815cb20a7d83c00b67478d71ad
;;; Fact-ids: Name FStar.OrdMap.const_on; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(35,31-35,63); use=FStar.OrdMap.fst(35,31-35,63)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_447503815cb20a7d83c00b67478d71ad @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (let ((@lb7 (FStar.OrdSet.mem @x1 @x5 @x0 @x6)))
      (ite
       (= @lb7 (BoxBool true))
       (FStar.Pervasives.Native.Some @u2 @x3 @x4)
       (FStar.Pervasives.Native.None @u2 @x3))))
    :pattern ((ApplyTT (Tm_abs_447503815cb20a7d83c00b67478d71ad @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_447503815cb20a7d83c00b67478d71ad))
  :named interpretation_Tm_abs_447503815cb20a7d83c00b67478d71ad))
; free var typing
;;; Fact-ids: Name FStar.OrdMap.const_on; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(34,4-34,12); use=FStar.OrdMap.fst(34,4-34,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x3))
      (HasType @x5 @x2))
     (HasType (FStar.OrdMap.const_on @u0 @x1 @x2 @x3 @x4 @x5) (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
    :pattern ((FStar.OrdMap.const_on @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.OrdMap.const_on))
  :named typing_FStar.OrdMap.const_on))
; typing_Tm_abs_447503815cb20a7d83c00b67478d71ad
;;; Fact-ids: Name FStar.OrdMap.const_on; Namespace FStar.OrdMap
(assert
 (! ;; def=FStar.OrdMap.fst(35,31-35,63); use=FStar.OrdMap.fst(35,31-35,63)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_447503815cb20a7d83c00b67478d71ad @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_202b24d547338c58613bd2a6ac9c48f9 @x0 @u1 @x2))
    :pattern ((Tm_abs_447503815cb20a7d83c00b67478d71ad @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_447503815cb20a7d83c00b67478d71ad))
  :named typing_Tm_abs_447503815cb20a7d83c00b67478d71ad))
(push) ;; push{1
; universe local constant
(declare-fun uu___130 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (d: FStar.OrdSet.ordset k f)
;   (x: v)
;   (y: k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdSet.mem y d = FStar.OrdMap.contains y (FStar.OrdMap.const_on d x) ==> p pure_result
;     ) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let contains_const_on’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___130))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x2))
       (HasType @x4 @x1)
       (HasType @x5 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(138,55-138,57)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.OrdMap.fsti(159,36-159,73); use=FStar.OrdMap.fst(138,55-138,57)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(159,36-159,73); use=FStar.OrdMap.fst(138,55-138,57)
               (=
                (FStar.OrdSet.mem @x0 @x2 @x5 @x3)
                (FStar.OrdMap.contains
                 uu___130
                 @x0
                 @x1
                 @x2
                 @x5
                 (FStar.OrdMap.const_on uu___130 @x0 @x1 @x2 @x3 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(138,55-138,57)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(138,55-138,57)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(138,55-138,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(138,55-138,57)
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

; QUERY ID: (FStar.OrdMap.contains_const_on, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.contains_const_on
;;; Fact-ids: Name FStar.OrdMap.contains_const_on; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 (FStar.OrdSet.ordset @x1 @x3))
      (HasType @x5 @x2)
      (HasType @x6 @x1))
     ;; def=FStar.OrdMap.fsti(159,36-159,73); use=FStar.OrdMap.fst(138,4-138,21)
     (=
      (FStar.OrdSet.mem @x1 @x3 @x6 @x4)
      (FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.const_on @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern
     ((FStar.OrdMap.contains @u0 @x1 @x2 @x3 @x6 (FStar.OrdMap.const_on @u0 @x1 @x2 @x3 @x4 @x5)))
    :qid lemma_FStar.OrdMap.contains_const_on))
  :named lemma_FStar.OrdMap.contains_const_on))
(push) ;; push{1
; universe local constant
(declare-fun uu___165 () Universe)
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
 (! ;; def=FStar.OrdMap.fsti(164,40-164,44); use=FStar.OrdMap.fsti(164,24-164,29)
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
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (d: FStar.OrdSet.ordset k f)
;   (x: v)
;   (y: k)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   FStar.OrdSet.mem y d ==>
;   FStar.OrdMap.contains y (FStar.OrdMap.const_on d x) ==>
;   Some? (FStar.OrdMap.select y (FStar.OrdMap.const_on d x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.OrdMap.select_const_on’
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
   ;; def=FStar.OrdMap.fsti(163,0-166,72); use=FStar.OrdMap.fsti(163,0-166,72)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___165))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x2))
       (HasType @x4 @x1)
       (HasType @x5 @x0)
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=FStar.OrdMap.fsti(165,39-165,46); use=FStar.OrdMap.fsti(165,39-165,46)
       (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x2 @x5 @x3))
       ;; def=FStar.OrdMap.fsti(165,52-165,77); use=FStar.OrdMap.fsti(165,52-165,77)
       (BoxBool_proj_0
        (FStar.OrdMap.contains
         uu___165
         @x0
         @x1
         @x2
         @x5
         (FStar.OrdMap.const_on uu___165 @x0 @x1 @x2 @x3 @x4))))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(165,89-165,114)
      (or
       label_1
       ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.OrdMap.fsti(165,89-165,114)
       (BoxBool_proj_0
        (FStar.Pervasives.Native.uu___is_Some
         uu___165
         @x1
         (FStar.OrdMap.select
          uu___165
          @x0
          @x1
          @x2
          @x5
          (FStar.OrdMap.const_on uu___165 @x0 @x1 @x2 @x3 @x4))))))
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

; QUERY ID: (FStar.OrdMap.select_const_on, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___165 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (d: FStar.OrdSet.ordset k f)
;   (x: v)
;   (y: k).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.OrdSet.mem y d ==>
;           FStar.OrdMap.contains y (FStar.OrdMap.const_on d x) /\
;           (FStar.OrdMap.select y (FStar.OrdMap.const_on d x)).v == x) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let select_const_on’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___165))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 (FStar.OrdSet.ordset @x0 @x2))
       (HasType @x4 @x1)
       (HasType @x5 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(140,53-140,55)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              (implies
               ;; def=FStar.OrdMap.fsti(165,39-165,46); use=FStar.OrdMap.fst(140,53-140,55)
               (BoxBool_proj_0 (FStar.OrdSet.mem @x0 @x2 @x5 @x3))
               ;; def=FStar.OrdMap.fsti(165,51-165,120); use=FStar.OrdMap.fst(140,53-140,55)
               (and
                ;; def=FStar.OrdMap.fsti(165,52-165,77); use=FStar.OrdMap.fst(140,53-140,55)
                (or
                 label_2
                 ;; def=FStar.OrdMap.fsti(165,52-165,77); use=FStar.OrdMap.fst(140,53-140,55)
                 (BoxBool_proj_0
                  (FStar.OrdMap.contains
                   uu___165
                   @x0
                   @x1
                   @x2
                   @x5
                   (FStar.OrdMap.const_on uu___165 @x0 @x1 @x2 @x3 @x4))))
                ;; def=FStar.OrdMap.fsti(165,81-165,119); use=FStar.OrdMap.fst(140,53-140,55)
                (or
                 label_3
                 ;; def=FStar.OrdMap.fsti(165,81-165,119); use=FStar.OrdMap.fst(140,53-140,55)
                 (=
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___165
                   @x1
                   (FStar.OrdMap.select
                    uu___165
                    @x0
                    @x1
                    @x2
                    @x5
                    (FStar.OrdMap.const_on uu___165 @x0 @x1 @x2 @x3 @x4)))
                  @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(140,53-140,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(140,53-140,55)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(140,53-140,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(140,53-140,55)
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.OrdMap.select_const_on, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___135 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype) (v: Type) (f: FStar.OrdSet.cmp k) (x: k) (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.OrdMap.select x (FStar.OrdMap.remove x m) == FStar.Pervasives.Native.None ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_rem1’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___135))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.OrdMap.ordmap uu___135 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(142,44-142,46)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.OrdMap.fsti(169,48-170,77); use=FStar.OrdMap.fst(142,44-142,46)
              (or
               label_2
               ;; def=FStar.OrdMap.fsti(169,48-170,77); use=FStar.OrdMap.fst(142,44-142,46)
               (=
                (FStar.OrdMap.select
                 uu___135
                 @x0
                 @x1
                 @x2
                 @x3
                 (FStar.OrdMap.remove uu___135 @x0 @x1 @x2 @x3 @x4))
                (FStar.Pervasives.Native.None uu___135 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(142,44-142,46)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(142,44-142,46)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(142,44-142,46)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(142,44-142,46)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x6 Term))
          (! (implies
            (HasType @x6 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x5 @x6)))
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

; QUERY ID: (FStar.OrdMap.sel_rem1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.sel_rem1
;;; Fact-ids: Name FStar.OrdMap.sel_rem1; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3)))
     ;; def=FStar.OrdMap.fsti(169,48-170,77); use=FStar.OrdMap.fst(142,4-142,12)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5))
      (FStar.Pervasives.Native.None @u0 @x2)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x4 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x5)))
    :qid lemma_FStar.OrdMap.sel_rem1))
  :named lemma_FStar.OrdMap.sel_rem1))
(push) ;; push{1
; universe local constant
(declare-fun uu___167 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (x': k)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(x == x') ==> FStar.OrdMap.select x' (FStar.OrdMap.remove x m) == FStar.OrdMap.select x' m
;         ) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sel_rem2’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___167))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.OrdMap.ordmap uu___167 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(144,47-144,49)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              (implies
               ;; def=FStar.OrdMap.fsti(174,49-174,57); use=FStar.OrdMap.fst(144,47-144,49)
               (not
                ;; def=FStar.OrdMap.fsti(174,49-174,57); use=FStar.OrdMap.fst(144,47-144,49)
                (= @x3 @x4))
               ;; def=FStar.OrdMap.fsti(175,49-176,94); use=FStar.OrdMap.fst(144,47-144,49)
               (or
                label_2
                ;; def=FStar.OrdMap.fsti(175,49-176,94); use=FStar.OrdMap.fst(144,47-144,49)
                (=
                 (FStar.OrdMap.select
                  uu___167
                  @x0
                  @x1
                  @x2
                  @x4
                  (FStar.OrdMap.remove uu___167 @x0 @x1 @x2 @x3 @x5))
                 (FStar.OrdMap.select uu___167 @x0 @x1 @x2 @x4 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(144,47-144,49)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(144,47-144,49)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(144,47-144,49)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(144,47-144,49)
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

; QUERY ID: (FStar.OrdMap.sel_rem2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.OrdMap.sel_rem2
;;; Fact-ids: Name FStar.OrdMap.sel_rem2; Namespace FStar.OrdMap
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 Prims.eqtype)
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.OrdSet.cmp @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1)
      (HasType @x6 (FStar.OrdMap.ordmap @u0 @x1 @x2 @x3))
      ;; def=FStar.OrdMap.fsti(174,49-174,57); use=FStar.OrdMap.fst(144,4-144,12)
      (not
       ;; def=FStar.OrdMap.fsti(174,49-174,57); use=FStar.OrdMap.fst(144,4-144,12)
       (= @x4 @x5)))
     ;; def=FStar.OrdMap.fsti(175,49-176,94); use=FStar.OrdMap.fst(144,4-144,12)
     (=
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x6))
      (FStar.OrdMap.select @u0 @x1 @x2 @x3 @x5 @x6)))
    :pattern
     ((FStar.OrdMap.select @u0 @x1 @x2 @x3 @x5 (FStar.OrdMap.remove @u0 @x1 @x2 @x3 @x4 @x6)))
    :qid lemma_FStar.OrdMap.sel_rem2))
  :named lemma_FStar.OrdMap.sel_rem2))
(push) ;; push{1
; universe local constant
(declare-fun uu___197 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.eqtype)
;   (v: Type)
;   (f: FStar.OrdSet.cmp k)
;   (x: k)
;   (y: v)
;   (x': k)
;   (m: FStar.OrdMap.ordmap k v f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(x == x') ==>
;           FStar.OrdMap.equal (FStar.OrdMap.update x y (FStar.OrdMap.remove x' m))
;             (FStar.OrdMap.remove x' (FStar.OrdMap.update x y m))) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rem_upd’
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
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (Tm_type uu___197))
       (HasType @x2 (FStar.OrdSet.cmp @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x1)
       (HasType @x5 @x0)
       (HasType @x6 (FStar.OrdMap.ordmap uu___197 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.OrdMap.fst(146,48-146,50)
          (forall ((@x8 Term))
           (! (implies
             (and
              (or label_1 (HasType @x8 Prims.unit))
              (implies
               ;; def=FStar.OrdMap.fsti(180,50-180,58); use=FStar.OrdMap.fst(146,48-146,50)
               (not
                ;; def=FStar.OrdMap.fsti(180,50-180,58); use=FStar.OrdMap.fst(146,48-146,50)
                (= @x3 @x5))
               ;; def=FStar.OrdMap.fsti(181,50-182,100); use=FStar.OrdMap.fst(146,48-146,50)
               (or
                label_2
                ;; def=FStar.OrdMap.fsti(181,50-182,100); use=FStar.OrdMap.fst(146,48-146,50)
                (Valid
                 ;; def=FStar.OrdMap.fsti(181,50-182,100); use=FStar.OrdMap.fst(146,48-146,50)
                 (FStar.OrdMap.equal
                  uu___197
                  @x0
                  @x1
                  @x2
                  (FStar.OrdMap.update
                   uu___197
                   @x0
                   @x1
                   @x2
                   @x3
                   @x4
                   (FStar.OrdMap.remove uu___197 @x0 @x1 @x2 @x5 @x6))
                  (FStar.OrdMap.remove
                   uu___197
                   @x0
                   @x1
                   @x2
                   @x5
                   (FStar.OrdMap.update uu___197 @x0 @x1 @x2 @x3 @x4 @x6)))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(146,48-146,50)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(146,48-146,50)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(146,48-146,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.OrdMap.fst(146,48-146,50)
               (ApplyTT @x7 @x8)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x8 Term))
          (! (implies
            (HasType @x8 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x7 @x8)))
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

; QUERY ID: (FStar.OrdMap.rem_upd, 1)
; STATUS: unsat
