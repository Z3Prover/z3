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

(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Properties.tot_ord (Term) Term)
(declare-fun FStar.Seq.Properties.total_order (Term Term) Term)
(declare-fun FStar.Seq.Sorted.sorted_pred (Term Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 (Term Term Term Term) Term)
(declare-fun Tm_abs_2b0ad558d86ef8bab761a029f2d7626b (Term Term Term Term) Term)
(declare-fun Tm_abs_3f5b3b818c9f0322e80380d373adea4d (Term Term) Term)
(declare-fun Tm_abs_41df18bdc27f65559c03246730a77806 (Term Term Term) Term)
(declare-fun Tm_abs_86c2232049ba98db42e8f6d360efe23f (Term Term) Term)
(declare-fun Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 (Term Term) Term)
(declare-fun Tm_abs_9183b808f20bf40d301f196a10dba8ee (Term Term Term) Term)
(declare-fun Tm_abs_ddee84ca1d2ac29950ae68869a352131 (Term Term Term) Term)
; j: k: nat{k < length s} -> Prims.GTot prop
(declare-fun Tm_arrow_70433d22480328d2993edfeb95b84d6c (Term Term) Term)
; _: a -> Prims.prop
(declare-fun Tm_arrow_81e65de2755319ee661cc1adc7d951e3 (Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 (Term) Term)
(declare-fun Tm_refine_bfee24de0a02daebc80201253b983289 (Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1))
     (and
      ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_81e65de2755319ee661cc1adc7d951e3))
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
; interpretation_Tm_arrow_70433d22480328d2993edfeb95b84d6c
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(21,15-21,34); use=FStar.Seq.Sorted.fst(21,9-21,35)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_70433d22480328d2993edfeb95b84d6c @x1 @x2))
     (and
      ;; def=FStar.Seq.Sorted.fst(21,15-21,34); use=FStar.Seq.Sorted.fst(21,9-21,35)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_70433d22480328d2993edfeb95b84d6c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_70433d22480328d2993edfeb95b84d6c @x1 @x2)))
    :qid FStar.Seq.Sorted_interpretation_Tm_arrow_70433d22480328d2993edfeb95b84d6c))
  :named FStar.Seq.Sorted_interpretation_Tm_arrow_70433d22480328d2993edfeb95b84d6c))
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.Seq.Properties.total_order
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(155,5-155,16); use=FStar.Seq.Properties.fsti(155,5-155,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Seq.Properties.total_order @x0 @x1)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_Forall U_zero @x0 (Tm_abs_3f5b3b818c9f0322e80380d373adea4d @x0 @x1))
       (Prims.l_Forall U_zero @x0 (Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 @x0 @x1)))
      (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1))))
    :pattern ((FStar.Seq.Properties.total_order @x0 @x1))
    :qid defn_equation_FStar.Seq.Properties.total_order))
  :named defn_equation_FStar.Seq.Properties.total_order))
; Equation for FStar.Seq.Sorted.sorted_pred
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(20,4-20,15); use=FStar.Seq.Sorted.fst(20,4-20,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2)
     (Prims.l_Forall
      U_zero
      (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2)
      (Tm_abs_ddee84ca1d2ac29950ae68869a352131 @x0 @x2 @x1)))
    :pattern ((FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
    :qid defn_equation_FStar.Seq.Sorted.sorted_pred))
  :named defn_equation_FStar.Seq.Sorted.sorted_pred))
; Equation for FStar.Seq.Properties.tot_ord
;;; Fact-ids: Name FStar.Seq.Properties.tot_ord; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(159,5-159,12); use=FStar.Seq.Properties.fsti(159,5-159,12)
  (forall ((@x0 Term))
   (! (= (FStar.Seq.Properties.tot_ord @x0) (Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 @x0))
    :pattern ((FStar.Seq.Properties.tot_ord @x0))
    :qid equation_FStar.Seq.Properties.tot_ord))
  :named equation_FStar.Seq.Properties.tot_ord))
; Equation for FStar.Seq.Properties.total_order
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(155,5-155,16); use=FStar.Seq.Properties.fsti(155,5-155,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Seq.Properties.total_order @x0 @x1))
     ;; def=FStar.Seq.Properties.fsti(156,4-158,56); use=FStar.Seq.Properties.fsti(156,4-158,56)
     (and
      ;; def=FStar.Seq.Properties.fsti(156,4-156,21); use=FStar.Seq.Properties.fsti(156,4-156,21)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 @x0)
         ;; def=FStar.Seq.Properties.fsti(156,15-156,20); use=FStar.Seq.Properties.fsti(156,15-156,20)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x2)))
        :qid equation_FStar.Seq.Properties.total_order.1))
      ;; def=FStar.Seq.Properties.fsti(157,7-157,62); use=FStar.Seq.Properties.fsti(157,7-157,62)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x0) (HasType @x3 @x0))
         ;; def=FStar.Seq.Properties.fsti(157,22-157,61); use=FStar.Seq.Properties.fsti(157,22-157,61)
         (iff
          ;; def=FStar.Seq.Properties.fsti(157,22-157,41); use=FStar.Seq.Properties.fsti(157,22-157,41)
          (and
           ;; def=FStar.Seq.Properties.fsti(157,23-157,30); use=FStar.Seq.Properties.fsti(157,23-157,30)
           (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
           ;; def=FStar.Seq.Properties.fsti(157,34-157,40); use=FStar.Seq.Properties.fsti(157,34-157,40)
           (not (= @x2 @x3)))
          (not (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2)))))
        :qid equation_FStar.Seq.Properties.total_order.2))
      ;; def=FStar.Seq.Properties.fsti(158,7-158,56); use=FStar.Seq.Properties.fsti(158,7-158,56)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 @x0)
          (HasType @x3 @x0)
          (HasType @x4 @x0)
          ;; def=FStar.Seq.Properties.fsti(158,25-158,32); use=FStar.Seq.Properties.fsti(158,25-158,32)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.Seq.Properties.fsti(158,36-158,43); use=FStar.Seq.Properties.fsti(158,36-158,43)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x4)))
         ;; def=FStar.Seq.Properties.fsti(158,48-158,55); use=FStar.Seq.Properties.fsti(158,48-158,55)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x4)))
        :qid equation_FStar.Seq.Properties.total_order.3))))
    :pattern ((FStar.Seq.Properties.total_order @x0 @x1))
    :qid equation_FStar.Seq.Properties.total_order))
  :named equation_FStar.Seq.Properties.total_order))
; Equation for FStar.Seq.Sorted.sorted_pred
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(20,4-20,15); use=FStar.Seq.Sorted.fst(20,4-20,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
     ;; def=FStar.Seq.Sorted.fst(21,2-21,73); use=FStar.Seq.Sorted.fst(21,2-21,73)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
         (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
         ;; def=FStar.Seq.Sorted.fst(21,37-21,43); use=FStar.Seq.Sorted.fst(21,37-21,43)
         (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4)))
        ;; def=FStar.Seq.Sorted.fst(21,48-21,73); use=FStar.Seq.Sorted.fst(21,48-21,73)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 @x3))
          (FStar.Seq.Base.index U_zero @x0 @x2 @x4))))
       :qid equation_FStar.Seq.Sorted.sorted_pred.1)))
    :pattern ((FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
    :qid equation_FStar.Seq.Sorted.sorted_pred))
  :named equation_FStar.Seq.Sorted.sorted_pred))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.l_iff
;;; Fact-ids: Name Prims.l_iff; Namespace Prims
(assert
 (! ;; def=Prims.fst(190,4-190,9); use=Prims.fst(190,4-190,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.l_iff @x0 @x1) (Prims.l_and (Prims.l_imp @x0 @x1) (Prims.l_imp @x1 @x0)))
    :pattern ((Prims.l_iff @x0 @x1))
    :qid equation_Prims.l_iff))
  :named equation_Prims.l_iff))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; haseq for Tm_refine_160fe7faad9a466b3cae8455bac5be60
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))))
    :qid haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named haseqTm_refine_160fe7faad9a466b3cae8455bac5be60))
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
; haseq for Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8
;;; Fact-ids: Name FStar.Seq.Properties.tot_ord; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(159,26-159,65); use=FStar.Seq.Properties.fsti(159,26-159,65)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 @x0)))
     (Valid (Prims.hasEq U_zero (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 @x0))))
    :qid haseqTm_refine_a01e88865b4bbd2f0a4bcb261b6760a8))
  :named haseqTm_refine_a01e88865b4bbd2f0a4bcb261b6760a8))
; haseq for Tm_refine_bfee24de0a02daebc80201253b983289
;;; Fact-ids: Name FStar.Seq.Properties.seq_mem_k; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(421,39-421,62); use=FStar.Seq.Properties.fsti(421,39-421,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1))))
    :qid haseqTm_refine_bfee24de0a02daebc80201253b983289))
  :named haseqTm_refine_bfee24de0a02daebc80201253b983289))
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
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(158,21-158,55); use=FStar.Seq.Properties.fsti(158,21-158,55)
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
; interpretation_Tm_abs_2b0ad558d86ef8bab761a029f2d7626b
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(21,9-21,73); use=FStar.Seq.Sorted.fst(21,9-21,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_2b0ad558d86ef8bab761a029f2d7626b @x1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThanOrEqual @x3 @x0))
      (Prims.b2t
       (ApplyTT
        (ApplyTT @x4 (FStar.Seq.Base.index U_zero @x1 @x2 @x3))
        (FStar.Seq.Base.index U_zero @x1 @x2 @x0)))))
    :pattern ((ApplyTT (Tm_abs_2b0ad558d86ef8bab761a029f2d7626b @x1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_2b0ad558d86ef8bab761a029f2d7626b))
  :named interpretation_Tm_abs_2b0ad558d86ef8bab761a029f2d7626b))
; interpretation_Tm_abs_3f5b3b818c9f0322e80380d373adea4d
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(156,4-156,21); use=FStar.Seq.Properties.fsti(156,4-156,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_3f5b3b818c9f0322e80380d373adea4d @x1 @x2) @x0)
     (Prims.b2t (ApplyTT (ApplyTT @x2 @x0) @x0)))
    :pattern ((ApplyTT (Tm_abs_3f5b3b818c9f0322e80380d373adea4d @x1 @x2) @x0))
    :qid interpretation_Tm_abs_3f5b3b818c9f0322e80380d373adea4d))
  :named interpretation_Tm_abs_3f5b3b818c9f0322e80380d373adea4d))
; interpretation_Tm_abs_41df18bdc27f65559c03246730a77806
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(158,21-158,55); use=FStar.Seq.Properties.fsti(158,21-158,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_41df18bdc27f65559c03246730a77806))
  :named interpretation_Tm_abs_41df18bdc27f65559c03246730a77806))
; interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(158,18-158,55); use=FStar.Seq.Properties.fsti(158,18-158,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_41df18bdc27f65559c03246730a77806 @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x1 @x2) @x0))
    :qid interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
  :named interpretation_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
; interpretation_Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(157,18-157,61); use=FStar.Seq.Properties.fsti(157,18-157,61)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 @x1 @x2) @x0)
     (Prims.l_Forall U_zero @x1 (Tm_abs_9183b808f20bf40d301f196a10dba8ee @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363))
  :named interpretation_Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363))
; interpretation_Tm_abs_9183b808f20bf40d301f196a10dba8ee
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(157,18-157,61); use=FStar.Seq.Properties.fsti(157,18-157,61)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_9183b808f20bf40d301f196a10dba8ee @x1 @x2 @x3) @x0)
     (Prims.l_iff
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x2 @x3) @x0))
       (Prims.b2t (Prims.op_disEquality @x1 @x3 @x0)))
      (Prims.b2t (Prims.op_Negation (ApplyTT (ApplyTT @x2 @x0) @x3)))))
    :pattern ((ApplyTT (Tm_abs_9183b808f20bf40d301f196a10dba8ee @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_9183b808f20bf40d301f196a10dba8ee))
  :named interpretation_Tm_abs_9183b808f20bf40d301f196a10dba8ee))
; interpretation_Tm_abs_ddee84ca1d2ac29950ae68869a352131
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(21,9-21,73); use=FStar.Seq.Sorted.fst(21,9-21,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ddee84ca1d2ac29950ae68869a352131 @x1 @x2 @x3) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2)
      (Tm_abs_2b0ad558d86ef8bab761a029f2d7626b @x1 @x2 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_ddee84ca1d2ac29950ae68869a352131 @x1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_ddee84ca1d2ac29950ae68869a352131))
  :named interpretation_Tm_abs_ddee84ca1d2ac29950ae68869a352131))
; kinding_Tm_arrow_70433d22480328d2993edfeb95b84d6c
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(21,15-21,34); use=FStar.Seq.Sorted.fst(21,9-21,35)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_70433d22480328d2993edfeb95b84d6c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_70433d22480328d2993edfeb95b84d6c @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_70433d22480328d2993edfeb95b84d6c))
  :named kinding_Tm_arrow_70433d22480328d2993edfeb95b84d6c))
; kinding_Tm_arrow_81e65de2755319ee661cc1adc7d951e3
;;; Fact-ids: Name FStar.List.Tot.Base.list_ref; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(580,40-585,19); use=FStar.List.Tot.Base.fst(585,8-585,19)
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
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(158,7-158,56); use=FStar.Seq.Properties.fsti(158,7-158,56)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(158,7-158,56); use=FStar.Seq.Properties.fsti(158,7-158,56)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x2 @x0)
         (HasType @x3 @x0)
         (HasType @x4 @x0)
         ;; def=FStar.Seq.Properties.fsti(158,25-158,32); use=FStar.Seq.Properties.fsti(158,25-158,32)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
         ;; def=FStar.Seq.Properties.fsti(158,36-158,43); use=FStar.Seq.Properties.fsti(158,36-158,43)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x4)))
        ;; def=FStar.Seq.Properties.fsti(158,48-158,55); use=FStar.Seq.Properties.fsti(158,48-158,55)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x4)))
       :qid l_quant_interp_13290f8ff6f17469666d3a46827e1429.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1))))
    :qid l_quant_interp_13290f8ff6f17469666d3a46827e1429))
  :named l_quant_interp_13290f8ff6f17469666d3a46827e1429))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(156,4-156,21); use=FStar.Seq.Properties.fsti(156,4-156,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_3f5b3b818c9f0322e80380d373adea4d @x0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(156,4-156,21); use=FStar.Seq.Properties.fsti(156,4-156,21)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 @x0)
        ;; def=FStar.Seq.Properties.fsti(156,15-156,20); use=FStar.Seq.Properties.fsti(156,15-156,20)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x2)))
       :qid l_quant_interp_2ca35cee3704d84f2caa3a7de309cf02.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_3f5b3b818c9f0322e80380d373adea4d @x0 @x1))))
    :qid l_quant_interp_2ca35cee3704d84f2caa3a7de309cf02))
  :named l_quant_interp_2ca35cee3704d84f2caa3a7de309cf02))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(157,7-157,62); use=FStar.Seq.Properties.fsti(157,7-157,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.l_Forall U_zero @x0 (Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 @x0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(157,7-157,62); use=FStar.Seq.Properties.fsti(157,7-157,62)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and (HasType @x2 @x0) (HasType @x3 @x0))
        ;; def=FStar.Seq.Properties.fsti(157,22-157,61); use=FStar.Seq.Properties.fsti(157,22-157,61)
        (iff
         ;; def=FStar.Seq.Properties.fsti(157,22-157,41); use=FStar.Seq.Properties.fsti(157,22-157,41)
         (and
          ;; def=FStar.Seq.Properties.fsti(157,23-157,30); use=FStar.Seq.Properties.fsti(157,23-157,30)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=FStar.Seq.Properties.fsti(157,34-157,40); use=FStar.Seq.Properties.fsti(157,34-157,40)
          (not (= @x2 @x3)))
         (not (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2)))))
       :qid l_quant_interp_a43838fb41d3698794fe6d5f32721b3b.1)))
    :pattern ((Valid (Prims.l_Forall U_zero @x0 (Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 @x0 @x1))))
    :qid l_quant_interp_a43838fb41d3698794fe6d5f32721b3b))
  :named l_quant_interp_a43838fb41d3698794fe6d5f32721b3b))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(21,2-21,73); use=FStar.Seq.Sorted.fst(21,2-21,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1)
       (Tm_abs_ddee84ca1d2ac29950ae68869a352131 @x0 @x1 @x2)))
     ;; def=FStar.Seq.Sorted.fst(21,2-21,73); use=FStar.Seq.Sorted.fst(21,2-21,73)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1))
         (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1))
         ;; def=FStar.Seq.Sorted.fst(21,37-21,43); use=FStar.Seq.Sorted.fst(21,37-21,43)
         (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4)))
        ;; def=FStar.Seq.Sorted.fst(21,48-21,73); use=FStar.Seq.Sorted.fst(21,48-21,73)
        (BoxBool_proj_0
         (ApplyTT
          (ApplyTT @x2 (FStar.Seq.Base.index U_zero @x0 @x1 @x3))
          (FStar.Seq.Base.index U_zero @x0 @x1 @x4))))
       :qid l_quant_interp_a51b565859adf084f5ce66da41b117e4.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1)
        (Tm_abs_ddee84ca1d2ac29950ae68869a352131 @x0 @x1 @x2))))
    :qid l_quant_interp_a51b565859adf084f5ce66da41b117e4))
  :named l_quant_interp_a51b565859adf084f5ce66da41b117e4))
; Lemma: FStar.Seq.Base.hasEq_lemma
;;; Fact-ids: Name FStar.Seq.Base.hasEq_lemma; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
      (Valid
       ;; def=FStar.Seq.Base.fsti(163,43-163,52); use=FStar.Seq.Base.fsti(163,43-163,52)
       (Prims.hasEq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
     (Valid
      ;; def=FStar.Seq.Base.fsti(163,63-163,78); use=FStar.Seq.Base.fsti(163,63-163,78)
      (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1)))
    :qid lemma_FStar.Seq.Base.hasEq_lemma))
  :named lemma_FStar.Seq.Base.hasEq_lemma))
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
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Base.fsti(32,40-32,52)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_interpretation_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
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
;;; Fact-ids: Name FStar.Seq.Properties.tot_ord; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(159,26-159,65); use=FStar.Seq.Properties.fsti(159,26-159,65)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 @x2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x2))
      ;; def=FStar.Seq.Properties.fsti(159,49-159,64); use=FStar.Seq.Properties.fsti(159,49-159,64)
      (Valid
       ;; def=FStar.Seq.Properties.fsti(159,49-159,64); use=FStar.Seq.Properties.fsti(159,49-159,64)
       (FStar.Seq.Properties.total_order @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 @x2)))
    :qid refinement_interpretation_Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8))
  :named refinement_interpretation_Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_mem_k; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(421,39-421,62); use=FStar.Seq.Properties.fsti(421,39-421,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bfee24de0a02daebc80201253b983289 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(421,45-421,61); use=FStar.Seq.Properties.fsti(421,45-421,61)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bfee24de0a02daebc80201253b983289 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bfee24de0a02daebc80201253b983289))
  :named refinement_interpretation_Tm_refine_bfee24de0a02daebc80201253b983289))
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
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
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
;;; Fact-ids: Name FStar.Seq.Properties.tot_ord; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(159,26-159,65); use=FStar.Seq.Properties.fsti(159,26-159,65)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8))
  :named refinement_kinding_Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_mem_k; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(421,39-421,62); use=FStar.Seq.Properties.fsti(421,39-421,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bfee24de0a02daebc80201253b983289))
  :named refinement_kinding_Tm_refine_bfee24de0a02daebc80201253b983289))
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
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,4-32,9); use=FStar.Seq.Base.fsti(32,4-32,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType (FStar.Seq.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.index))
  :named typing_FStar.Seq.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.length; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(26,4-26,10); use=FStar.Seq.Base.fsti(26,4-26,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Seq.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.length))
  :named typing_FStar.Seq.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Seq.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid typing_FStar.Seq.Base.seq))
  :named typing_FStar.Seq.Base.seq))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.tot_ord; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(159,5-159,12); use=FStar.Seq.Properties.fsti(159,5-159,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType (FStar.Seq.Properties.tot_ord @x0) (Tm_type U_zero)))
    :pattern ((FStar.Seq.Properties.tot_ord @x0))
    :qid typing_FStar.Seq.Properties.tot_ord))
  :named typing_FStar.Seq.Properties.tot_ord))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(155,5-155,16); use=FStar.Seq.Properties.fsti(155,5-155,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0)))
     (HasType (FStar.Seq.Properties.total_order @x0 @x1) Prims.prop))
    :pattern ((FStar.Seq.Properties.total_order @x0 @x1))
    :qid typing_FStar.Seq.Properties.total_order))
  :named typing_FStar.Seq.Properties.total_order))
; free var typing
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(20,4-20,15); use=FStar.Seq.Sorted.fst(20,4-20,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
      (HasType @x2 (FStar.Seq.Base.seq U_zero @x0)))
     (HasType (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
    :qid typing_FStar.Seq.Sorted.sorted_pred))
  :named typing_FStar.Seq.Sorted.sorted_pred))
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
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
; typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(158,21-158,55); use=FStar.Seq.Properties.fsti(158,21-158,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x0 @x1 @x2 @x3)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5 @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
  :named typing_Tm_abs_13ce7046f40a171e7d8bb75b8923d9c5))
; typing_Tm_abs_2b0ad558d86ef8bab761a029f2d7626b
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(21,9-21,73); use=FStar.Seq.Sorted.fst(21,9-21,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_2b0ad558d86ef8bab761a029f2d7626b @x0 @x1 @x2 @x3)
     (Tm_arrow_70433d22480328d2993edfeb95b84d6c @x0 @x1))
    :pattern ((Tm_abs_2b0ad558d86ef8bab761a029f2d7626b @x0 @x1 @x2 @x3))
    :qid typing_Tm_abs_2b0ad558d86ef8bab761a029f2d7626b))
  :named typing_Tm_abs_2b0ad558d86ef8bab761a029f2d7626b))
; typing_Tm_abs_3f5b3b818c9f0322e80380d373adea4d
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(156,4-156,21); use=FStar.Seq.Properties.fsti(156,4-156,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_3f5b3b818c9f0322e80380d373adea4d @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_3f5b3b818c9f0322e80380d373adea4d @x0 @x1))
    :qid typing_Tm_abs_3f5b3b818c9f0322e80380d373adea4d))
  :named typing_Tm_abs_3f5b3b818c9f0322e80380d373adea4d))
; typing_Tm_abs_41df18bdc27f65559c03246730a77806
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(158,21-158,55); use=FStar.Seq.Properties.fsti(158,21-158,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_41df18bdc27f65559c03246730a77806 @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_41df18bdc27f65559c03246730a77806 @x0 @x1 @x2))
    :qid typing_Tm_abs_41df18bdc27f65559c03246730a77806))
  :named typing_Tm_abs_41df18bdc27f65559c03246730a77806))
; typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(158,18-158,55); use=FStar.Seq.Properties.fsti(158,18-158,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_86c2232049ba98db42e8f6d360efe23f @x0 @x1))
    :qid typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
  :named typing_Tm_abs_86c2232049ba98db42e8f6d360efe23f))
; typing_Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(157,18-157,61); use=FStar.Seq.Properties.fsti(157,18-157,61)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 @x0 @x1)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363 @x0 @x1))
    :qid typing_Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363))
  :named typing_Tm_abs_8cc0081f4e3d5b7a5352d98b5efd5363))
; typing_Tm_abs_9183b808f20bf40d301f196a10dba8ee
;;; Fact-ids: Name FStar.Seq.Properties.total_order; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(157,18-157,61); use=FStar.Seq.Properties.fsti(157,18-157,61)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_9183b808f20bf40d301f196a10dba8ee @x0 @x1 @x2)
     (Tm_arrow_81e65de2755319ee661cc1adc7d951e3 @x0))
    :pattern ((Tm_abs_9183b808f20bf40d301f196a10dba8ee @x0 @x1 @x2))
    :qid typing_Tm_abs_9183b808f20bf40d301f196a10dba8ee))
  :named typing_Tm_abs_9183b808f20bf40d301f196a10dba8ee))
; typing_Tm_abs_ddee84ca1d2ac29950ae68869a352131
;;; Fact-ids: Name FStar.Seq.Sorted.sorted_pred; Namespace FStar.Seq.Sorted
(assert
 (! ;; def=FStar.Seq.Sorted.fst(21,9-21,73); use=FStar.Seq.Sorted.fst(21,9-21,73)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_ddee84ca1d2ac29950ae68869a352131 @x0 @x1 @x2)
     (Tm_arrow_70433d22480328d2993edfeb95b84d6c @x0 @x1))
    :pattern ((Tm_abs_ddee84ca1d2ac29950ae68869a352131 @x0 @x1 @x2))
    :qid typing_Tm_abs_ddee84ca1d2ac29950ae68869a352131))
  :named typing_Tm_abs_ddee84ca1d2ac29950ae68869a352131))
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
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_a8f57ff9ad8618af437b97677fe37aff (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(44,53-44,116); use=FStar.Seq.Sorted.fst(44,53-44,116)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named refinement_kinding_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(44,53-44,116); use=FStar.Seq.Sorted.fst(44,53-44,116)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Seq.Sorted.fst(44,53-44,116)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(44,53-44,58)
       (and
        ;; def=FStar.Seq.Sorted.fst(44,69-44,77); use=FStar.Seq.Sorted.fst(44,53-44,58)
        (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(44,53-44,58)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.unit)
            ;; def=FStar.Seq.Sorted.fst(44,88-44,115); use=FStar.Seq.Sorted.fst(44,53-44,58)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT @x4 (FStar.Seq.Base.index U_zero @x5 @x6 @x2))
              (FStar.Seq.Base.index U_zero @x5 @x6 @x3))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(44,53-44,116)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(44,53-44,116)
            (= @x7 @x1)))
          :qid refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
; haseq for Tm_refine_a8f57ff9ad8618af437b97677fe37aff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(44,53-44,116); use=FStar.Seq.Sorted.fst(44,53-44,116)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named haseqTm_refine_a8f57ff9ad8618af437b97677fe37aff))
; i: nat{i < length s} -> j: nat{j < length s}   -> Lemma (requires i <= j) (ensures f (index s i) (index s j))
(declare-fun Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 (Term Term Term) Term)
; kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(44,7-44,116); use=FStar.Seq.Sorted.fst(44,7-44,116)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(44,7-44,116); use=FStar.Seq.Sorted.fst(44,7-44,116)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x2 @x3 @x4)))
    :qid FStar.Seq.Sorted_pre_typing_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named FStar.Seq.Sorted_pre_typing_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(44,7-44,116); use=FStar.Seq.Sorted.fst(44,7-44,116)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Sorted.fst(44,7-44,116); use=FStar.Seq.Sorted.fst(44,7-44,116)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(44,53-44,58)
          (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))
          (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
          (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x4 @x5 @x3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Sorted.fst(44,7-44,116); use=FStar.Seq.Sorted.fst(44,7-44,116)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x1 @x2 @x3)))
    :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))




; i: k: nat{k < length s} -> j: k: nat{k < length s} -> p: squash (i <= j)   -> Prims.GTot (squash (f (index s i) (index s j)))
(declare-fun Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 (Term Term Term) Term)
; kinding_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(46,17-46,103); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1))
  :named kinding_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(46,17-46,103); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 @x2 @x3 @x4)))
    :qid FStar.Seq.Sorted_pre_typing_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1))
  :named FStar.Seq.Sorted_pre_typing_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1))
; interpretation_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(46,17-46,103); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 @x1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Sorted.fst(46,17-46,103); use=FStar.Seq.Sorted.fst(46,1-49,94)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
          (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
          (HasType @x6 (Prims.squash (Prims.b2t (Prims.op_LessThanOrEqual @x4 @x5)))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Prims.squash
           (Prims.b2t
            (ApplyTT
             (ApplyTT @x3 (FStar.Seq.Base.index U_zero @x1 @x2 @x4))
             (FStar.Seq.Base.index U_zero @x1 @x2 @x5))))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Sorted.fst(46,17-46,103); use=FStar.Seq.Sorted.fst(46,1-49,94)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1.2))
      ;; def=FStar.Seq.Sorted.fst(46,17-46,103); use=FStar.Seq.Sorted.fst(46,1-49,94)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
          (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 @x1 @x2 @x3)))
    :qid FStar.Seq.Sorted_interpretation_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1))
  :named FStar.Seq.Sorted_interpretation_Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1))


(declare-fun Tm_refine_fa5f8b943782379499f9f168795d4e55 (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Seq.Sorted.fst(49,21-49,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa5f8b943782379499f9f168795d4e55))
  :named refinement_kinding_Tm_refine_fa5f8b943782379499f9f168795d4e55))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Seq.Sorted.fst(49,21-49,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Seq.Sorted.fst(49,21-49,34)
      (implies
       ;; def=FStar.Seq.Sorted.fst(46,50-46,58); use=FStar.Seq.Sorted.fst(49,21-49,34)
       (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
       ;; def=FStar.Seq.Sorted.fst(46,75-46,102); use=FStar.Seq.Sorted.fst(49,21-49,34)
       (BoxBool_proj_0
        (ApplyTT
         (ApplyTT @x4 (FStar.Seq.Base.index U_zero @x5 @x6 @x2))
         (FStar.Seq.Base.index U_zero @x5 @x6 @x3))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_fa5f8b943782379499f9f168795d4e55))
  :named refinement_interpretation_Tm_refine_fa5f8b943782379499f9f168795d4e55))
; haseq for Tm_refine_fa5f8b943782379499f9f168795d4e55
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(32,46-32,55); use=FStar.Seq.Sorted.fst(49,21-49,34)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_fa5f8b943782379499f9f168795d4e55))
  :named haseqTm_refine_fa5f8b943782379499f9f168795d4e55))



(declare-fun Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,30-232,43); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a))
  :named refinement_kinding_Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,30-232,43); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Seq.Sorted.fst(46,1-49,94)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(46,1-49,94)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Seq.Sorted.fst(49,55-49,93); use=FStar.Seq.Sorted.fst(46,1-49,94)
           (implies
            ;; def=FStar.Seq.Sorted.fst(49,56-49,62); use=FStar.Seq.Sorted.fst(46,1-49,94)
            (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
            ;; def=FStar.Seq.Sorted.fst(49,67-49,92); use=FStar.Seq.Sorted.fst(46,1-49,94)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT @x4 (FStar.Seq.Base.index U_zero @x5 @x6 @x2))
              (FStar.Seq.Base.index U_zero @x5 @x6 @x3)))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(46,1-49,94)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(46,1-49,94)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a))
  :named refinement_interpretation_Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a))
; haseq for Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.fsti(232,30-232,43); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a))
  :named haseqTm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a))
; x: k: nat{k < length s} -> y: k: nat{k < length s}   -> Lemma (ensures x <= y ==> f (index s x) (index s y))
(declare-fun Tm_arrow_e882ed4c1ece1373d52712976fa2b98f (Term Term Term) Term)
; kinding_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(48,43-48,64); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_e882ed4c1ece1373d52712976fa2b98f @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_e882ed4c1ece1373d52712976fa2b98f @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f))
  :named kinding_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(48,43-48,64); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e882ed4c1ece1373d52712976fa2b98f @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e882ed4c1ece1373d52712976fa2b98f @x2 @x3 @x4)))
    :qid FStar.Seq.Sorted_pre_typing_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f))
  :named FStar.Seq.Sorted_pre_typing_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f))
; interpretation_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(48,43-48,64); use=FStar.Seq.Sorted.fst(46,1-49,94)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e882ed4c1ece1373d52712976fa2b98f @x1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Sorted.fst(48,43-48,64); use=FStar.Seq.Sorted.fst(46,1-49,94)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
          (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_11e1842df9ef86a81d3c4a2fe3e0c21a @x4 @x5 @x3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Sorted.fst(48,43-48,64); use=FStar.Seq.Sorted.fst(46,1-49,94)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e882ed4c1ece1373d52712976fa2b98f @x1 @x2 @x3)))
    :qid FStar.Seq.Sorted_interpretation_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f))
  :named FStar.Seq.Sorted_interpretation_Tm_arrow_e882ed4c1ece1373d52712976fa2b98f))


; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a)
;   (g:
;   (i: Prims.nat{i < FStar.Seq.Base.length s} -> j: Prims.nat{j < FStar.Seq.Base.length s}
;       -> FStar.Pervasives.Lemma (requires i <= j)
;           (ensures f (FStar.Seq.Base.index s i) (FStar.Seq.Base.index s j)))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.Seq.Sorted.sorted_pred f s ==> p pure_result) ==>
;     (forall (i: k: Prims.nat{k < FStar.Seq.Base.length s})
;         (j: k: Prims.nat{k < FStar.Seq.Base.length s})
;         (p: Prims.squash (i <= j)).
;         (* - Could not prove post-condition *) i <= j) /\
;     (forall (any_result:
;         (
;               i: k: Prims.nat{k < FStar.Seq.Base.length s} ->
;               j: k: Prims.nat{k < FStar.Seq.Base.length s} ->
;               p: Prims.squash (i <= j)
;             -> Prims.GTot (Prims.squash (f (FStar.Seq.Base.index s i) (FStar.Seq.Base.index s j)))))
;       .
;         (forall (i: k: Prims.nat{k < FStar.Seq.Base.length s})
;             (j: k: Prims.nat{k < FStar.Seq.Base.length s}).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               (forall (pure_result: Prims.unit).
;                   (i <= j ==> f (FStar.Seq.Base.index s i) (FStar.Seq.Base.index s j)) ==>
;                   p pure_result) ==>
;               (forall (b:
;                   Prims.squash (i <= j ==> f (FStar.Seq.Base.index s i) (FStar.Seq.Base.index s j)))
;                   (any_result:
;                   Prims.squash (i <= j ==> f (FStar.Seq.Base.index s i) (FStar.Seq.Base.index s j)))
;                 .
;                   p any_result)) /\
;         (forall (any_result:
;             (
;                   x: k: Prims.nat{k < FStar.Seq.Base.length s} ->
;                   y: k: Prims.nat{k < FStar.Seq.Base.length s}
;                 -> FStar.Pervasives.Lemma
;                   (ensures x <= y ==> f (FStar.Seq.Base.index s x) (FStar.Seq.Base.index s y))))
;             (pure_result: Prims.unit).
;             (forall (x: k: Prims.nat{k < FStar.Seq.Base.length s})
;                 (y: k: Prims.nat{k < FStar.Seq.Base.length s}).
;                 x <= y ==> f (FStar.Seq.Base.index s x) (FStar.Seq.Base.index s y)) ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_sorted_pred’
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
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x2 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(46,1-49,94)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Seq.Sorted.fst(45,10-45,30); use=FStar.Seq.Sorted.fst(46,1-49,94)
              (or
               label_2
               ;; def=FStar.Seq.Sorted.fst(45,10-45,30); use=FStar.Seq.Sorted.fst(46,1-49,94)
               (Valid
                ;; def=FStar.Seq.Sorted.fst(45,10-45,30); use=FStar.Seq.Sorted.fst(46,1-49,94)
                (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(46,1-49,94)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(46,1-49,94)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(46,1-49,94)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(46,1-49,94)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(46,1-49,94)
         (and
          ;; def=FStar.Seq.Sorted.fst(46,1-49,94); use=FStar.Seq.Sorted.fst(46,1-49,94)
          (forall ((@x5 Term) (@x6 Term) (@x7 Term))
           (! (implies
             (and
              (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
              (HasType @x6 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
              (HasType @x7 (Prims.squash (Prims.b2t (Prims.op_LessThanOrEqual @x5 @x6)))))
             ;; def=FStar.Seq.Sorted.fst(44,69-44,77); use=FStar.Seq.Sorted.fst(47,4-47,5)
             (or
              label_3
              ;; def=FStar.Seq.Sorted.fst(44,69-44,77); use=FStar.Seq.Sorted.fst(47,4-47,5)
              (<= (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x6))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(46,1-49,94)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (Tm_arrow_8f25cbebe7a69c9e3f7f885d485694a1 @x0 @x2 @x1))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(46,1-49,94)
             (and
              ;; def=FStar.Seq.Sorted.fst(46,1-49,94); use=FStar.Seq.Sorted.fst(46,1-49,94)
              (forall ((@x6 Term) (@x7 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
                  (HasType @x7 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2)))
                 ;; def=Prims.fst(373,4-373,44); use=FStar.Seq.Sorted.fst(46,1-49,94)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(49,4-49,45)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (or label_4 (HasType @x9 Prims.unit))
                         (implies
                          ;; def=FStar.Seq.Sorted.fst(49,56-49,62); use=FStar.Seq.Sorted.fst(49,4-49,45)
                          (<= (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x7))
                          ;; def=FStar.Seq.Sorted.fst(49,67-49,92); use=FStar.Seq.Sorted.fst(49,4-49,45)
                          (or
                           label_5
                           ;; def=FStar.Seq.Sorted.fst(49,67-49,92); use=FStar.Seq.Sorted.fst(49,4-49,45)
                           (BoxBool_proj_0
                            (ApplyTT
                             (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                             (FStar.Seq.Base.index U_zero @x0 @x2 @x7))))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(49,4-49,45)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(49,4-49,45)
                         (ApplyTT @x8 @x9)))
                       :pattern
                        (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(49,4-49,45)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(49,4-49,45)
                          (ApplyTT @x8 @x9)))
                       :qid @query.7)))
                    ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(49,4-49,45)
                    (forall ((@x9 Term))
                     (! (implies
                       (HasType @x9 (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x6 @x7 @x1 @x0 @x2))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(49,4-49,45)
                       (forall ((@x10 Term))
                        (! (implies
                          (HasType
                           @x10
                           (Tm_refine_fa5f8b943782379499f9f168795d4e55 @x6 @x7 @x1 @x0 @x2))
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(49,4-49,45)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(49,4-49,45)
                           (ApplyTT @x8 @x10)))
                         :qid @query.9)))
                      :qid @query.8)))
                   :qid @query.6)))
                :qid @query.5))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(46,1-49,94)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (Tm_arrow_e882ed4c1ece1373d52712976fa2b98f @x0 @x2 @x1))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(48,18-48,32)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.unit)
                     ;; def=FStar.Classical.fsti(233,12-233,43); use=FStar.Seq.Sorted.fst(48,18-48,32)
                     (forall ((@x8 Term) (@x9 Term))
                      (! (implies
                        (and
                         (HasType @x8 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
                         (HasType @x9 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
                         ;; def=FStar.Seq.Sorted.fst(49,56-49,62); use=FStar.Seq.Sorted.fst(48,18-48,32)
                         (<= (BoxInt_proj_0 @x8) (BoxInt_proj_0 @x9)))
                        ;; def=FStar.Seq.Sorted.fst(49,67-49,92); use=FStar.Seq.Sorted.fst(48,18-48,32)
                        (BoxBool_proj_0
                         (ApplyTT
                          (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 @x8))
                          (FStar.Seq.Base.index U_zero @x0 @x2 @x9))))
                       :qid @query.12)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(48,18-48,32)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(48,18-48,32)
                     (ApplyTT @x4 @x7)))
                   :qid @query.11)))
                :qid @query.10))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Sorted.intro_sorted_pred, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
; Equation for FStar.Seq.Properties.tail
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.tail @u0 @x1 @x2)
     (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 1) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.tail))
  :named equation_FStar.Seq.Properties.tail))
; haseq for Tm_refine_0ce91af3d6762ea7d913b870f9e33a01
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1))))
    :qid haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named haseqTm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; haseq for Tm_refine_1628fa8159c35bdaa68f121a383a6a00
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2))))
    :qid haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named haseqTm_refine_1628fa8159c35bdaa68f121a383a6a00))
; haseq for Tm_refine_1ba8fd8bb363097813064c67740b2de5
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2))))
    :qid haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named haseqTm_refine_1ba8fd8bb363097813064c67740b2de5))
; haseq for Tm_refine_2ba3c396db0f8da46e306c3240572295
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
  :named haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
; haseq for Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1))))
    :qid haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named haseqTm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; haseq for Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named haseqTm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; haseq for Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1))))
    :qid haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; haseq for Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named haseqTm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; Lemma: FStar.Seq.Base.lemma_index_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x4 @x3)))
     ;; def=FStar.Seq.Base.fsti(160,11-160,53); use=FStar.Seq.Base.fsti(160,11-160,53)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 (Prims.op_Addition @x5 @x3))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_slice))
  :named lemma_FStar.Seq.Base.lemma_index_slice))
; Lemma: FStar.Seq.Base.lemma_len_slice
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_slice; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(129,11-129,41); use=FStar.Seq.Base.fsti(129,11-129,41)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (Prims.op_Subtraction @x4 @x3)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Base.lemma_len_slice))
  :named lemma_FStar.Seq.Base.lemma_len_slice))
; Lemma: FStar.Seq.Properties.lemma_tail_slice
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(279,11-279,52); use=FStar.Seq.Properties.fsti(279,11-279,52)
     (=
      (FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 (BoxInt 1)) @x4)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Properties.lemma_tail_slice))
  :named lemma_FStar.Seq.Properties.lemma_tail_slice))
; Lemma: FStar.Seq.Properties.slice_is_empty
;;; Fact-ids: Name FStar.Seq.Properties.slice_is_empty; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(608,11-608,37); use=FStar.Seq.Properties.fsti(608,11-608,37)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3) (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x3))
    :qid lemma_FStar.Seq.Properties.slice_is_empty))
  :named lemma_FStar.Seq.Properties.slice_is_empty))
; Lemma: FStar.Seq.Properties.slice_length
;;; Fact-ids: Name FStar.Seq.Properties.slice_length; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(616,11-616,38); use=FStar.Seq.Properties.fsti(616,11-616,38)
     (= (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.slice_length))
  :named lemma_FStar.Seq.Properties.slice_length))
; Lemma: FStar.Seq.Properties.slice_slice
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x3 @x1 @x2))
      (HasType @x5 Prims.nat)
      (HasType @x6 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x5 @x4 @x3)))
     ;; def=FStar.Seq.Properties.fsti(628,11-628,71); use=FStar.Seq.Properties.fsti(628,11-628,71)
     (=
      (FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 @x5) (Prims.op_Addition @x3 @x6))))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) @x5 @x6))
    :qid lemma_FStar.Seq.Properties.slice_slice))
  :named lemma_FStar.Seq.Properties.slice_slice))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(46,37-46,47); use=FStar.Seq.Base.fsti(46,37-46,47)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_interpretation_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(382,68-382,87); use=FStar.Seq.Properties.fsti(382,68-382,87)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_interpretation_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(625,12-625,20); use=FStar.Seq.Properties.fsti(625,12-625,20)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(625,24-625,37); use=FStar.Seq.Properties.fsti(625,24-625,37)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_interpretation_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,94-158,103); use=FStar.Seq.Base.fsti(158,94-158,103)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_interpretation_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_interpretation_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Properties.fsti(40,28-40,40)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(158,60-158,66); use=FStar.Seq.Base.fsti(158,60-158,66)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Base.fsti(158,70-158,83); use=FStar.Seq.Base.fsti(158,70-158,83)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_interpretation_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_find_aux; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(382,59-382,89); use=FStar.Seq.Properties.fsti(382,59-382,89)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1628fa8159c35bdaa68f121a383a6a00 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
  :named refinement_kinding_Tm_refine_1628fa8159c35bdaa68f121a383a6a00))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.slice_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(625,2-625,40); use=FStar.Seq.Properties.fsti(625,2-625,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ba8fd8bb363097813064c67740b2de5 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
  :named refinement_kinding_Tm_refine_1ba8fd8bb363097813064c67740b2de5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Seq.Base.fsti(64,43-64,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
  :named refinement_kinding_Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,54-158,84); use=FStar.Seq.Base.fsti(158,54-158,84)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
  :named refinement_kinding_Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,4-46,9); use=FStar.Seq.Base.fsti(46,4-46,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Seq.Base.empty @u0 @x1) (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1)))
    :pattern ((FStar.Seq.Base.empty @u0 @x1))
    :qid typing_FStar.Seq.Base.empty))
  :named typing_FStar.Seq.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,4-64,9); use=FStar.Seq.Base.fsti(64,4-64,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 @u0 @x3 @x1 @x2)))
     (HasType (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.slice))
  :named typing_FStar.Seq.Base.slice))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.tail @u0 @x1 @x2) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.tail))
  :named typing_FStar.Seq.Properties.tail))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Subtraction @x0 @x1) Prims.int))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid typing_Prims.op_Subtraction))
  :named typing_Prims.op_Subtraction))
(push) ;; push{1
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7eb15b6576cb792dd00b6755245e5150 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(54,2-54,23); use=FStar.Seq.Sorted.fst(54,2-54,23)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
  :named refinement_kinding_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(54,2-54,23); use=FStar.Seq.Sorted.fst(54,2-54,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x2))
      ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(54,10-54,22)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x2 @x1)) (BoxInt_proj_0 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x2)))
    :qid refinement_interpretation_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
  :named refinement_interpretation_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
; haseq for Tm_refine_7eb15b6576cb792dd00b6755245e5150
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(54,2-54,23); use=FStar.Seq.Sorted.fst(54,2-54,23)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0))))
    :qid haseqTm_refine_7eb15b6576cb792dd00b6755245e5150))
  :named haseqTm_refine_7eb15b6576cb792dd00b6755245e5150))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 1}).
;   0 < FStar.Seq.Base.length s /\
;   (forall (any_result: Prims.int).
;       0 == any_result ==>
;       (forall (any_result: a).
;           FStar.Seq.Base.index s 0 == any_result ==> 1 < FStar.Seq.Base.length s)) /\
;   (f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) ==>
;     FStar.Seq.Base.length s > 1 ==> FStar.Seq.Base.length s > 0) /\
;   (forall (any_result: Prims.prop).
;       f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) /\
;       FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Properties.tail s) ==
;       any_result ==>
;       0 < FStar.Seq.Base.length s /\
;       (forall (any_result: Prims.int).
;           0 == any_result ==>
;           (forall (any_result: a).
;               FStar.Seq.Base.index s 0 == any_result ==> 1 < FStar.Seq.Base.length s)) /\
;       (f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) ==>
;         FStar.Seq.Base.length s > 1 ==> FStar.Seq.Base.length s > 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Sorted.sorted_pred_cons_lemma’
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
   ;; def=FStar.Seq.Sorted.fst(51,0-55,106); use=FStar.Seq.Sorted.fst(51,0-55,106)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(52,5-55,106)
      (and
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,30-55,31)
       (or
        label_1
        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,30-55,31)
        (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(55,18-55,74)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.int)
           ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(55,18-55,74)
           (= (BoxInt 0) @x3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(55,18-55,74)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              ;; def=FStar.Seq.Sorted.fst(55,18-55,74); use=FStar.Seq.Sorted.fst(55,18-55,74)
              (= (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)) @x4))
             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,42-55,43)
             (or
              label_2
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,42-55,43)
              (< (BoxInt_proj_0 (BoxInt 1)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)))))
            :qid @query.2)))
         :qid @query.1))
       (implies
        (and
         ;; def=FStar.Seq.Sorted.fst(55,19-55,44); use=FStar.Seq.Sorted.fst(55,19-55,44)
         (BoxBool_proj_0
          (ApplyTT
           (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
           (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 1))))
         ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(55,71-55,72)
         (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 1))))
        ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(55,71-55,72)
        (or
         label_3
         ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(55,71-55,72)
         (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(52,5-55,106)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Seq.Sorted.fst(52,5-55,106)
           (=
            (Prims.l_and
             (Prims.b2t
              (ApplyTT
               (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
               (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 1))))
             (FStar.Seq.Sorted.sorted_pred @x0 @x1 (FStar.Seq.Properties.tail U_zero @x0 @x2)))
            @x3))
          ;; def=FStar.Seq.Sorted.fst(54,2-55,44); use=FStar.Seq.Sorted.fst(55,85-55,105)
          (and
           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,2-55,7)
           (or
            label_4
            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,85-55,105)
            (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(55,85-55,105)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.int)
               ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(55,85-55,105)
               (= (BoxInt 0) @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(55,85-55,105)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 @x0)
                  ;; def=FStar.Seq.Sorted.fst(55,2-55,7); use=FStar.Seq.Sorted.fst(55,85-55,105)
                  (= (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)) @x5))
                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,2-55,7)
                 (or
                  label_5
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(55,85-55,105)
                  (<
                   (BoxInt_proj_0 (BoxInt 1))
                   (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)))))
                :qid @query.5)))
             :qid @query.4))
           (implies
            (and
             ;; def=FStar.Seq.Sorted.fst(55,19-55,44); use=FStar.Seq.Sorted.fst(55,85-55,105)
             (BoxBool_proj_0
              (ApplyTT
               (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
               (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 1))))
             ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(55,85-55,105)
             (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 1))))
            ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(55,71-55,72)
            (or
             label_6
             ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(55,85-55,105)
             (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_cons_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Equality (Term Term Term) Term)
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
(push) ;; push{1
(declare-fun label_21 () Bool)
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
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
(declare-fun Tm_refine_7eb15b6576cb792dd00b6755245e5150 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(54,2-54,23); use=FStar.Seq.Sorted.fst(56,4-56,26)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
  :named refinement_kinding_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(54,2-54,23); use=FStar.Seq.Sorted.fst(56,4-56,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x2))
      ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(56,4-56,26)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x2 @x1)) (BoxInt_proj_0 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x2)))
    :qid refinement_interpretation_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
  :named refinement_interpretation_Tm_refine_7eb15b6576cb792dd00b6755245e5150))
; haseq for Tm_refine_7eb15b6576cb792dd00b6755245e5150
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(54,2-54,23); use=FStar.Seq.Sorted.fst(56,4-56,26)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0))))
    :qid haseqTm_refine_7eb15b6576cb792dd00b6755245e5150))
  :named haseqTm_refine_7eb15b6576cb792dd00b6755245e5150))






(declare-fun Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Sorted.fst(61,20-61,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_85bc84a5341d41cc9ed56e787e95ff13))
  :named refinement_kinding_Tm_refine_85bc84a5341d41cc9ed56e787e95ff13))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Sorted.fst(61,20-61,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(61,20-61,25)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x2 (FStar.Seq.Properties.tail U_zero @x2 @x3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_85bc84a5341d41cc9ed56e787e95ff13))
  :named refinement_interpretation_Tm_refine_85bc84a5341d41cc9ed56e787e95ff13))
; haseq for Tm_refine_85bc84a5341d41cc9ed56e787e95ff13
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Sorted.fst(61,20-61,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 @x0 @x1))))
    :qid haseqTm_refine_85bc84a5341d41cc9ed56e787e95ff13))
  :named haseqTm_refine_85bc84a5341d41cc9ed56e787e95ff13))




(declare-fun Tm_refine_a8f57ff9ad8618af437b97677fe37aff (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(57,42-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named refinement_kinding_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(57,42-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Seq.Sorted.fst(56,35-63,30)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(56,35-63,30)
       (and
        ;; def=FStar.Seq.Sorted.fst(57,58-57,66); use=FStar.Seq.Sorted.fst(56,35-63,30)
        (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(56,35-63,30)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.unit)
            ;; def=FStar.Seq.Sorted.fst(57,77-57,104); use=FStar.Seq.Sorted.fst(56,35-63,30)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT @x4 (FStar.Seq.Base.index U_zero @x5 @x6 @x2))
              (FStar.Seq.Base.index U_zero @x5 @x6 @x3))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(56,35-63,30)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(56,35-63,30)
            (= @x7 @x1)))
          :qid refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
; haseq for Tm_refine_a8f57ff9ad8618af437b97677fe37aff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(57,42-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named haseqTm_refine_a8f57ff9ad8618af437b97677fe37aff))
; i: k: nat{k < length s} -> j: k: nat{k < length s}   -> Lemma (requires i <= j) (ensures f (index s i) (index s j))
(declare-fun Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 (Term Term Term) Term)
; kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(57,17-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(57,17-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x2 @x3 @x4)))
    :qid FStar.Seq.Sorted_pre_typing_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named FStar.Seq.Sorted_pre_typing_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(57,17-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Sorted.fst(57,17-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(56,35-63,30)
          (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))
          (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
          (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x4 @x5 @x3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Sorted.fst(57,17-57,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x1 @x2 @x3)))
    :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 1}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) /\
;     FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Properties.tail s) /\
;     (forall (pure_result: Prims.unit). FStar.Seq.Sorted.sorted_pred f s ==> p pure_result) ==>
;     (forall (i: k: Prims.nat{k < FStar.Seq.Base.length s})
;         (j: k: Prims.nat{k < FStar.Seq.Base.length s}).
;         (* - Could not prove post-condition *)
;         forall (p: Prims.pure_post Prims.unit).
;           i <= j /\
;           (forall (pure_result: Prims.unit).
;               f (FStar.Seq.Base.index s i) (FStar.Seq.Base.index s j) ==> p pure_result) ==>
;           (forall (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (i = 0 == true ==>
;                 (forall (k: Prims.pure_post Prims.unit).
;                     (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                     (j = 0 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;                     (~(j = 0 = true) ==>
;                       (forall (b: Prims.bool).
;                           j = 0 == b ==>
;                           0 < FStar.Seq.Base.length s /\
;                           (forall (any_result: Prims.int).
;                               0 == any_result ==>
;                               (forall (any_result: a).
;                                   FStar.Seq.Base.index s 0 == any_result ==>
;                                   (FStar.Seq.Base.length s > 1 ==> FStar.Seq.Base.length s > 0) /\
;                                   (forall (any_result:
;                                       s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 1}).
;                                       s == any_result ==>
;                                       (forall (any_result: FStar.Seq.Base.seq a).
;                                           FStar.Seq.Properties.tail s == any_result ==>
;                                           0 < FStar.Seq.Base.length (FStar.Seq.Properties.tail s))))
;                           ) /\
;                           (f (FStar.Seq.Base.index s 0)
;                               (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0) ==>
;                             (FStar.Seq.Base.length s > 1 ==> FStar.Seq.Base.length s > 0) /\
;                             (forall (any_result:
;                                 s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 1}).
;                                 s == any_result ==>
;                                 (forall (any_result: FStar.Seq.Base.seq a).
;                                     FStar.Seq.Properties.tail s == any_result ==>
;                                     0 < FStar.Seq.Base.length (FStar.Seq.Properties.tail s) /\
;                                     (forall (any_result: Prims.int).
;                                         0 == any_result ==>
;                                         (forall (any_result: a).
;                                             FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0 ==
;                                             any_result ==>
;                                             (FStar.Seq.Base.length s > 1 ==>
;                                               FStar.Seq.Base.length s > 0) /\
;                                             (forall (any_result:
;                                                 s:
;                                                 FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 1}).
;                                                 s == any_result ==>
;                                                 (forall (any_result: FStar.Seq.Base.seq a).
;                                                     FStar.Seq.Properties.tail s == any_result ==>
;                                                     j - 1 >= 0 /\
;                                                     j - 1 <
;                                                     FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                                           s)))))))) /\
;                           (forall (any_result: Prims.prop).
;                               f (FStar.Seq.Base.index s 0)
;                                 (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0) /\
;                               f (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0)
;                                 (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) (j - 1)) ==
;                               any_result ==>
;                               f (FStar.Seq.Base.index s 0)
;                                 (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0) /\
;                               f (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0)
;                                 (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) (j - 1)) /\
;                               (forall (pure_result: Prims.unit).
;                                   f (FStar.Seq.Base.index s 0)
;                                     (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0) /\
;                                   f (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) 0)
;                                     (FStar.Seq.Base.index (FStar.Seq.Properties.tail s) (j - 1)) ==>
;                                   k pure_result)))))) /\
;               (~(i = 0 = true) ==>
;                 (forall (b: Prims.bool).
;                     i = 0 == b ==>
;                     (FStar.Seq.Base.length s > 1 ==> FStar.Seq.Base.length s > 0) /\
;                     (forall (any_result: s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 1}).
;                         s == any_result ==>
;                         (forall (any_result: FStar.Seq.Base.seq a).
;                             FStar.Seq.Properties.tail s == any_result ==>
;                             i - 1 >= 0 /\
;                             i - 1 < FStar.Seq.Base.length (FStar.Seq.Properties.tail s) /\
;                             (forall (return_val:
;                                 i:
;                                 Prims.nat{i < FStar.Seq.Base.length (FStar.Seq.Properties.tail s)}).
;                                 return_val == i - 1 ==>
;                                 (forall (any_result: a).
;                                     FStar.Seq.Base.index (FStar.Seq.Properties.tail s) (i - 1) ==
;                                     any_result ==>
;                                     (FStar.Seq.Base.length s > 1 ==> FStar.Seq.Base.length s > 0) /\
;                                     (forall (any_result:
;                                         s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 1}).
;                                         s == any_result ==>
;                                         (forall (any_result: FStar.Seq.Base.seq a).
;                                             FStar.Seq.Properties.tail s == any_result ==>
;                                             j - 1 >= 0 /\
;                                             j - 1 <
;                                             FStar.Seq.Base.length (FStar.Seq.Properties.tail s) /\
;                                             (forall (return_val:
;                                                 i:
;                                                 Prims.nat
;                                                   { i <
;                                                     FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                                           s) }).
;                                                 return_val == j - 1 ==>
;                                                 (forall (any_result: a).
;                                                     FStar.Seq.Base.index (FStar.Seq.Properties.tail s
;                                                         )
;                                                       (j - 1) ==
;                                                     any_result ==>
;                                                     (forall (any_result: Prims.bool).
;                                                         f (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                   s)
;                                                               (i - 1))
;                                                           (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                   s)
;                                                               (j - 1)) ==
;                                                         any_result ==>
;                                                         (forall (any_result: Prims.prop).
;                                                             f (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                       s)
;                                                                   (i - 1))
;                                                               (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                       s)
;                                                                   (j - 1)) ==
;                                                             any_result ==>
;                                                             f (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                       s)
;                                                                   (i - 1))
;                                                               (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                       s)
;                                                                   (j - 1)) /\
;                                                             (forall (pure_result: Prims.unit).
;                                                                 f (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                           s)
;                                                                       (i - 1))
;                                                                   (FStar.Seq.Base.index (FStar.Seq.Properties.tail
;                                                                           s)
;                                                                       (j - 1)) ==>
;                                                                 k pure_result))))))))))))))) /\
;     (forall (any_result:
;         (
;               i: k: Prims.nat{k < FStar.Seq.Base.length s} ->
;               j: k: Prims.nat{k < FStar.Seq.Base.length s}
;             -> FStar.Pervasives.Lemma (requires i <= j)
;                 (ensures f (FStar.Seq.Base.index s i) (FStar.Seq.Base.index s j))))
;         (pure_result: Prims.unit).
;         FStar.Seq.Sorted.sorted_pred f s ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sorted_pred_cons_lemma’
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
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Seq.Sorted.fst(55,19-55,44); use=FStar.Seq.Sorted.fst(56,35-63,30)
          (BoxBool_proj_0
           (ApplyTT
            (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
            (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 1))))
          ;; def=FStar.Seq.Sorted.fst(55,48-55,73); use=FStar.Seq.Sorted.fst(56,35-63,30)
          (Valid
           ;; def=FStar.Seq.Sorted.fst(55,48-55,73); use=FStar.Seq.Sorted.fst(56,35-63,30)
           (FStar.Seq.Sorted.sorted_pred @x0 @x1 (FStar.Seq.Properties.tail U_zero @x0 @x2)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(56,35-63,30)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Seq.Sorted.fst(55,85-55,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
              (or
               label_2
               ;; def=FStar.Seq.Sorted.fst(55,85-55,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
               (Valid
                ;; def=FStar.Seq.Sorted.fst(55,85-55,105); use=FStar.Seq.Sorted.fst(56,35-63,30)
                (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(56,35-63,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(56,35-63,30)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(56,35-63,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(56,35-63,30)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(56,35-63,30)
         (and
          ;; def=FStar.Seq.Sorted.fst(56,35-63,30); use=FStar.Seq.Sorted.fst(56,35-63,30)
          (forall ((@x4 Term) (@x5 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
              (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2)))
             ;; def=Prims.fst(373,4-373,44); use=FStar.Seq.Sorted.fst(56,35-63,30)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                 ;; def=FStar.Seq.Sorted.fst(57,58-57,66); use=FStar.Seq.Sorted.fst(58,4-61,69)
                 (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(58,4-61,69)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (or label_3 (HasType @x7 Prims.unit))
                     ;; def=FStar.Seq.Sorted.fst(57,77-57,104); use=FStar.Seq.Sorted.fst(58,4-61,69)
                     (or
                      label_4
                      ;; def=FStar.Seq.Sorted.fst(57,77-57,104); use=FStar.Seq.Sorted.fst(58,4-61,69)
                      (BoxBool_proj_0
                       (ApplyTT
                        (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 @x4))
                        (FStar.Seq.Base.index U_zero @x0 @x2 @x5)))))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(58,4-61,69)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(58,4-61,69)
                     (ApplyTT @x6 @x7)))
                   :pattern
                    (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(58,4-61,69)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(58,4-61,69)
                      (ApplyTT @x6 @x7)))
                   :qid @query.5)))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(58,4-61,69)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                    ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(58,4-61,69)
                    (forall ((@x8 Term))
                     (! (implies
                       ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(58,4-61,69)
                       (Valid
                        ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(58,4-61,69)
                        (ApplyTT @x6 @x8))
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                       (Valid
                        ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                        (ApplyTT @x7 @x8)))
                      :weight 0
                      :pattern ((ApplyTT @x7 @x8))
                      :qid @query.7)))
                   ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Sorted.fst(58,4-61,69)
                   (and
                    (implies
                     ;; def=FStar.Seq.Sorted.fst(58,7-58,12); use=FStar.Seq.Sorted.fst(58,7-58,12)
                     (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) (BoxBool true))
                     ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(58,4-61,69)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                         ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(58,4-61,69)
                         (forall ((@x9 Term))
                          (! (implies
                            ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(58,4-61,69)
                            (Valid
                             ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(58,4-61,69)
                             (ApplyTT @x7 @x9))
                            ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                            (Valid
                             ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                             (ApplyTT @x8 @x9)))
                           :weight 0
                           :pattern ((ApplyTT @x8 @x9))
                           :qid @query.9)))
                        ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Sorted.fst(58,4-61,69)
                        (and
                         (implies
                          ;; def=FStar.Seq.Sorted.fst(59,9-59,14); use=FStar.Seq.Sorted.fst(59,9-59,14)
                          (= (Prims.op_Equality Prims.int @x5 (BoxInt 0)) (BoxBool true))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 Prims.unit)
                             ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                             (Valid
                              ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                              (ApplyTT @x8 @x9)))
                            :qid @query.10)))
                         (implies
                          ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Sorted.fst(58,4-61,69)
                          (not
                           ;; def=FStar.Seq.Sorted.fst(59,9-59,14); use=FStar.Seq.Sorted.fst(59,9-59,14)
                           (= (Prims.op_Equality Prims.int @x5 (BoxInt 0)) (BoxBool true)))
                          ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(58,4-61,69)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.bool)
                              ;; def=FStar.Seq.Sorted.fst(59,9-60,99); use=FStar.Seq.Sorted.fst(59,9-60,99)
                              (= (Prims.op_Equality Prims.int @x5 (BoxInt 0)) @x9))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                             (and
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,30-60,31)
                              (or
                               label_5
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,30-60,31)
                               (<
                                (BoxInt_proj_0 (BoxInt 0))
                                (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.int)
                                  ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                  (= (BoxInt 0) @x10))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 @x0)
                                     ;; def=FStar.Seq.Sorted.fst(60,18-60,99); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                     (= (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)) @x11))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                    (and
                                     (implies
                                      ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(60,46-60,47)
                                      (>
                                       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                                       (BoxInt_proj_0 (BoxInt 1)))
                                      ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(60,46-60,47)
                                      (or
                                       label_6
                                       ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(60,46-60,47)
                                       (>
                                        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                                        (BoxInt_proj_0 (BoxInt 0)))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x12
                                          (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0))
                                         ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                         (= @x2 @x12))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 (FStar.Seq.Base.seq U_zero @x0))
                                            ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                            (= (FStar.Seq.Properties.tail U_zero @x0 @x2) @x13))
                                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,49-60,50)
                                           (or
                                            label_7
                                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,49-60,50)
                                            (<
                                             (BoxInt_proj_0 (BoxInt 0))
                                             (BoxInt_proj_0
                                              (FStar.Seq.Base.length
                                               U_zero
                                               @x0
                                               (FStar.Seq.Properties.tail U_zero @x0 @x2))))))
                                          :qid @query.15)))
                                       :qid @query.14))))
                                   :qid @query.13)))
                                :qid @query.12))
                              (implies
                               ;; def=FStar.Seq.Sorted.fst(60,19-60,51); use=FStar.Seq.Sorted.fst(60,19-60,51)
                               (BoxBool_proj_0
                                (ApplyTT
                                 (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
                                 (FStar.Seq.Base.index
                                  U_zero
                                  @x0
                                  (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                  (BoxInt 0))))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(60,18-60,99)
                               (and
                                (implies
                                 ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(60,70-60,71)
                                 (>
                                  (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                                  (BoxInt_proj_0 (BoxInt 1)))
                                 ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(60,70-60,71)
                                 (or
                                  label_8
                                  ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(60,70-60,71)
                                  (>
                                   (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                                   (BoxInt_proj_0 (BoxInt 0)))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType @x10 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0))
                                    ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                    (= @x2 @x10))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 (FStar.Seq.Base.seq U_zero @x0))
                                       ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                       (= (FStar.Seq.Properties.tail U_zero @x0 @x2) @x11))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                      (and
                                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,73-60,74)
                                       (or
                                        label_9
                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,73-60,74)
                                        (<
                                         (BoxInt_proj_0 (BoxInt 0))
                                         (BoxInt_proj_0
                                          (FStar.Seq.Base.length
                                           U_zero
                                           @x0
                                           (FStar.Seq.Properties.tail U_zero @x0 @x2)))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 Prims.int)
                                           ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                           (= (BoxInt 0) @x12))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 @x0)
                                              ;; def=FStar.Seq.Sorted.fst(60,18-60,99); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                              (=
                                               (FStar.Seq.Base.index
                                                U_zero
                                                @x0
                                                (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                                (BoxInt 0))
                                               @x13))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                             (and
                                              (implies
                                               ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(60,89-60,90)
                                               (>
                                                (BoxInt_proj_0
                                                 (FStar.Seq.Base.length U_zero @x0 @x2))
                                                (BoxInt_proj_0 (BoxInt 1)))
                                               ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(60,89-60,90)
                                               (or
                                                label_10
                                                ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(60,89-60,90)
                                                (>
                                                 (BoxInt_proj_0
                                                  (FStar.Seq.Base.length U_zero @x0 @x2))
                                                 (BoxInt_proj_0 (BoxInt 0)))))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x14
                                                   (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0))
                                                  ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                                  (= @x2 @x14))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                                 (forall ((@x15 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x15 (FStar.Seq.Base.seq U_zero @x0))
                                                     ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.Seq.Sorted.fst(60,18-60,99)
                                                     (=
                                                      (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                                      @x15))
                                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,92-60,97)
                                                    (and
                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(60,92-60,97)
                                                     (or
                                                      label_11
                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(60,92-60,97)
                                                      (>=
                                                       (BoxInt_proj_0
                                                        (Prims.op_Subtraction @x5 (BoxInt 1)))
                                                       (BoxInt_proj_0 (BoxInt 0))))
                                                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,92-60,97)
                                                     (or
                                                      label_12
                                                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(60,92-60,97)
                                                      (<
                                                       (BoxInt_proj_0
                                                        (Prims.op_Subtraction @x5 (BoxInt 1)))
                                                       (BoxInt_proj_0
                                                        (FStar.Seq.Base.length
                                                         U_zero
                                                         @x0
                                                         (FStar.Seq.Properties.tail U_zero @x0 @x2)))))))
                                                   :qid @query.21)))
                                                :qid @query.20))))
                                            :qid @query.19)))
                                         :qid @query.18))))
                                     :qid @query.17)))
                                  :qid @query.16))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.prop)
                                  ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                  (=
                                   (Prims.l_and
                                    (Prims.b2t
                                     (ApplyTT
                                      (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
                                      (FStar.Seq.Base.index
                                       U_zero
                                       @x0
                                       (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                       (BoxInt 0))))
                                    (Prims.b2t
                                     (ApplyTT
                                      (ApplyTT
                                       @x1
                                       (FStar.Seq.Base.index
                                        U_zero
                                        @x0
                                        (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                        (BoxInt 0)))
                                      (FStar.Seq.Base.index
                                       U_zero
                                       @x0
                                       (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                       (Prims.op_Subtraction @x5 (BoxInt 1))))))
                                   @x10))
                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                 (and
                                  ;; def=FStar.Seq.Sorted.fst(60,19-60,51); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                  (or
                                   label_13
                                   ;; def=FStar.Seq.Sorted.fst(60,19-60,51); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                   (BoxBool_proj_0
                                    (ApplyTT
                                     (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
                                     (FStar.Seq.Base.index
                                      U_zero
                                      @x0
                                      (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                      (BoxInt 0)))))
                                  ;; def=FStar.Seq.Sorted.fst(60,55-60,98); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                  (or
                                   label_14
                                   ;; def=FStar.Seq.Sorted.fst(60,55-60,98); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                   (BoxBool_proj_0
                                    (ApplyTT
                                     (ApplyTT
                                      @x1
                                      (FStar.Seq.Base.index
                                       U_zero
                                       @x0
                                       (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                       (BoxInt 0)))
                                     (FStar.Seq.Base.index
                                      U_zero
                                      @x0
                                      (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                      (Prims.op_Subtraction @x5 (BoxInt 1))))))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.unit)
                                      ;; def=FStar.Seq.Sorted.fst(60,19-60,51); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                      (BoxBool_proj_0
                                       (ApplyTT
                                        (ApplyTT
                                         @x1
                                         (FStar.Seq.Base.index U_zero @x0 @x2 (BoxInt 0)))
                                        (FStar.Seq.Base.index
                                         U_zero
                                         @x0
                                         (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                         (BoxInt 0))))
                                      ;; def=FStar.Seq.Sorted.fst(60,55-60,98); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                      (BoxBool_proj_0
                                       (ApplyTT
                                        (ApplyTT
                                         @x1
                                         (FStar.Seq.Base.index
                                          U_zero
                                          @x0
                                          (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                          (BoxInt 0)))
                                        (FStar.Seq.Base.index
                                         U_zero
                                         @x0
                                         (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                         (Prims.op_Subtraction @x5 (BoxInt 1))))))
                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                     (Valid
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(60,11-60,17)
                                      (ApplyTT @x8 @x11)))
                                    :qid @query.23))))
                                :qid @query.22))))
                            :qid @query.11)))))
                       :qid @query.8)))
                    (implies
                     ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Sorted.fst(58,4-61,69)
                     (not
                      ;; def=FStar.Seq.Sorted.fst(58,7-58,12); use=FStar.Seq.Sorted.fst(58,7-58,12)
                      (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) (BoxBool true)))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(58,4-61,69)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Prims.bool)
                         ;; def=FStar.Seq.Sorted.fst(58,7-61,69); use=FStar.Seq.Sorted.fst(58,7-61,69)
                         (= (Prims.op_Equality Prims.int @x4 (BoxInt 0)) @x8))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                        (and
                         (implies
                          ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(61,32-61,33)
                          (>
                           (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                           (BoxInt_proj_0 (BoxInt 1)))
                          ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(61,32-61,33)
                          (or
                           label_15
                           ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(61,32-61,33)
                           (>
                            (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                            (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                         (forall ((@x9 Term))
                          (! (implies
                            (and
                             (HasType @x9 (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0))
                             ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Sorted.fst(58,4-61,69)
                             (= @x2 @x9))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                            (forall ((@x10 Term))
                             (! (implies
                               (and
                                (HasType @x10 (FStar.Seq.Base.seq U_zero @x0))
                                ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                (= (FStar.Seq.Properties.tail U_zero @x0 @x2) @x10))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                               (and
                                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(61,35-61,42)
                                (or
                                 label_16
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(61,35-61,42)
                                 (>=
                                  (BoxInt_proj_0 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                  (BoxInt_proj_0 (BoxInt 0))))
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(61,35-61,42)
                                (or
                                 label_17
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(61,35-61,42)
                                 (<
                                  (BoxInt_proj_0 (Prims.op_Subtraction @x4 (BoxInt 1)))
                                  (BoxInt_proj_0
                                   (FStar.Seq.Base.length
                                    U_zero
                                    @x0
                                    (FStar.Seq.Properties.tail U_zero @x0 @x2)))))
                                ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x11
                                     (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13 @x0 @x2))
                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                    (= @x11 (Prims.op_Subtraction @x4 (BoxInt 1))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (and
                                       (HasType @x12 @x0)
                                       ;; def=FStar.Seq.Sorted.fst(58,4-61,69); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                       (=
                                        (FStar.Seq.Base.index
                                         U_zero
                                         @x0
                                         (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                         (Prims.op_Subtraction @x4 (BoxInt 1)))
                                        @x12))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                      (and
                                       (implies
                                        ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(61,57-61,58)
                                        (>
                                         (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                                         (BoxInt_proj_0 (BoxInt 1)))
                                        ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(61,57-61,58)
                                        (or
                                         label_18
                                         ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(61,57-61,58)
                                         (>
                                          (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                                          (BoxInt_proj_0 (BoxInt 0)))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x13
                                            (Tm_refine_7eb15b6576cb792dd00b6755245e5150 @x0))
                                           ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                           (= @x2 @x13))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType @x14 (FStar.Seq.Base.seq U_zero @x0))
                                              ;; def=FStar.Seq.Base.fsti(32,23-32,24); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                              (= (FStar.Seq.Properties.tail U_zero @x0 @x2) @x14))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                             (and
                                              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(61,60-61,67)
                                              (or
                                               label_19
                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(61,60-61,67)
                                               (>=
                                                (BoxInt_proj_0 (Prims.op_Subtraction @x5 (BoxInt 1)))
                                                (BoxInt_proj_0 (BoxInt 0))))
                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(61,60-61,67)
                                              (or
                                               label_20
                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(61,60-61,67)
                                               (<
                                                (BoxInt_proj_0 (Prims.op_Subtraction @x5 (BoxInt 1)))
                                                (BoxInt_proj_0
                                                 (FStar.Seq.Base.length
                                                  U_zero
                                                  @x0
                                                  (FStar.Seq.Properties.tail U_zero @x0 @x2)))))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                              (forall ((@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x15
                                                   (Tm_refine_85bc84a5341d41cc9ed56e787e95ff13
                                                    @x0
                                                    @x2))
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                                  (= @x15 (Prims.op_Subtraction @x5 (BoxInt 1))))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                                 (forall ((@x16 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x16 @x0)
                                                     ;; def=FStar.Seq.Sorted.fst(58,4-61,69); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                                     (=
                                                      (FStar.Seq.Base.index
                                                       U_zero
                                                       @x0
                                                       (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                                       (Prims.op_Subtraction @x5 (BoxInt 1)))
                                                      @x16))
                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                                    (forall ((@x17 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x17 Prims.bool)
                                                        ;; def=Prims.fst(165,9-165,10); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                                        (=
                                                         (ApplyTT
                                                          (ApplyTT
                                                           @x1
                                                           (FStar.Seq.Base.index
                                                            U_zero
                                                            @x0
                                                            (FStar.Seq.Properties.tail
                                                             U_zero
                                                             @x0
                                                             @x2)
                                                            (Prims.op_Subtraction @x4 (BoxInt 1))))
                                                          (FStar.Seq.Base.index
                                                           U_zero
                                                           @x0
                                                           (FStar.Seq.Properties.tail U_zero @x0 @x2)
                                                           (Prims.op_Subtraction @x5 (BoxInt 1))))
                                                         @x17))
                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                                       (forall ((@x18 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x18 Prims.prop)
                                                           ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Sorted.fst(58,4-61,69)
                                                           (=
                                                            (Prims.b2t
                                                             (ApplyTT
                                                              (ApplyTT
                                                               @x1
                                                               (FStar.Seq.Base.index
                                                                U_zero
                                                                @x0
                                                                (FStar.Seq.Properties.tail
                                                                 U_zero
                                                                 @x0
                                                                 @x2)
                                                                (Prims.op_Subtraction @x4 (BoxInt 1))))
                                                              (FStar.Seq.Base.index
                                                               U_zero
                                                               @x0
                                                               (FStar.Seq.Properties.tail
                                                                U_zero
                                                                @x0
                                                                @x2)
                                                               (Prims.op_Subtraction @x5 (BoxInt 1)))))
                                                            @x18))
                                                          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(61,9-61,15)
                                                          (and
                                                           ;; def=FStar.Seq.Sorted.fst(61,16-61,69); use=FStar.Seq.Sorted.fst(61,9-61,15)
                                                           (or
                                                            label_21
                                                            ;; def=FStar.Seq.Sorted.fst(61,16-61,69); use=FStar.Seq.Sorted.fst(61,9-61,15)
                                                            (BoxBool_proj_0
                                                             (ApplyTT
                                                              (ApplyTT
                                                               @x1
                                                               (FStar.Seq.Base.index
                                                                U_zero
                                                                @x0
                                                                (FStar.Seq.Properties.tail
                                                                 U_zero
                                                                 @x0
                                                                 @x2)
                                                                (Prims.op_Subtraction @x4 (BoxInt 1))))
                                                              (FStar.Seq.Base.index
                                                               U_zero
                                                               @x0
                                                               (FStar.Seq.Properties.tail
                                                                U_zero
                                                                @x0
                                                                @x2)
                                                               (Prims.op_Subtraction @x5 (BoxInt 1))))))
                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(61,9-61,15)
                                                           (forall ((@x19 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x19 Prims.unit)
                                                               ;; def=FStar.Seq.Sorted.fst(61,16-61,69); use=FStar.Seq.Sorted.fst(61,9-61,15)
                                                               (BoxBool_proj_0
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  @x1
                                                                  (FStar.Seq.Base.index
                                                                   U_zero
                                                                   @x0
                                                                   (FStar.Seq.Properties.tail
                                                                    U_zero
                                                                    @x0
                                                                    @x2)
                                                                   (Prims.op_Subtraction
                                                                    @x4
                                                                    (BoxInt 1))))
                                                                 (FStar.Seq.Base.index
                                                                  U_zero
                                                                  @x0
                                                                  (FStar.Seq.Properties.tail
                                                                   U_zero
                                                                   @x0
                                                                   @x2)
                                                                  (Prims.op_Subtraction
                                                                   @x5
                                                                   (BoxInt 1))))))
                                                              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(61,9-61,15)
                                                              (Valid
                                                               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(61,9-61,15)
                                                               (ApplyTT @x7 @x19)))
                                                             :qid @query.35))))
                                                         :qid @query.34)))
                                                      :qid @query.33)))
                                                   :qid @query.32)))
                                                :qid @query.31))))
                                            :qid @query.30)))
                                         :qid @query.29))))
                                     :qid @query.28)))
                                  :qid @query.27))))
                              :qid @query.26)))
                           :qid @query.25))))
                       :qid @query.24)))))
                  :qid @query.6)))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(56,35-63,30)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x2 @x1))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(63,2-63,19)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.Seq.Sorted.fst(45,10-45,30); use=FStar.Seq.Sorted.fst(63,2-63,19)
                 (Valid
                  ;; def=FStar.Seq.Sorted.fst(45,10-45,30); use=FStar.Seq.Sorted.fst(63,2-63,19)
                  (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(63,2-63,19)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(63,2-63,19)
                 (ApplyTT @x3 @x5)))
               :qid @query.37)))
            :qid @query.36))))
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
(echo "label_21")
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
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

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_cons_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.sorted (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Seq.Properties.sorted.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Seq.Properties.sorted; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(123,8-123,14); use=FStar.Seq.Properties.fsti(123,8-123,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.sorted @u0 @x1 @x2 @x3)
     (FStar.Seq.Properties.sorted.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.Seq.Properties.sorted @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.Seq.Properties.sorted.fuel_instrumented))
  :named @fuel_correspondence_FStar.Seq.Properties.sorted.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Seq.Properties.sorted; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(123,8-123,14); use=FStar.Seq.Properties.fsti(123,8-123,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Seq.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.Seq.Properties.sorted.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.Seq.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.Seq.Properties.sorted.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Seq.Properties.sorted.fuel_instrumented))
; interpretation_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u2)))
    :qid FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named FStar.List.Tot.Properties_interpretation_Tm_arrow_89658856f370356e96101c71b04a880c))
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
; Equation for fuel-instrumented recursive function: FStar.Seq.Properties.sorted
;;; Fact-ids: Name FStar.Seq.Properties.sorted; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(123,8-123,14); use=FStar.Seq.Properties.fsti(123,8-123,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1))
      (HasType @x4 (FStar.Seq.Base.seq @u1 @x2)))
     (=
      (FStar.Seq.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 (Prims.op_LessThanOrEqual (FStar.Seq.Base.length @u1 @x2 @x4) (BoxInt 1))))
       (ite
        (= @lb5 (BoxBool true))
        (BoxBool true)
        (Prims.op_AmpAmp
         (ApplyTT
          (ApplyTT @x3 (FStar.Seq.Properties.head @u1 @x2 @x4))
          (FStar.Seq.Base.index @u1 @x2 @x4 (BoxInt 1)))
         (FStar.Seq.Properties.sorted.fuel_instrumented
          @u0
          @u1
          @x2
          @x3
          (FStar.Seq.Properties.tail @u1 @x2 @x4)))))))
    :weight 0
    :pattern ((FStar.Seq.Properties.sorted.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.Seq.Properties.sorted.fuel_instrumented))
  :named equation_with_fuel_FStar.Seq.Properties.sorted.fuel_instrumented))
; kinding_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Seq.Properties.sorted; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(123,8-123,14); use=FStar.Seq.Properties.fsti(123,8-123,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1))
      (HasType @x4 (FStar.Seq.Base.seq @u1 @x2)))
     (HasType (FStar.Seq.Properties.sorted.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((FStar.Seq.Properties.sorted.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Seq.Properties.sorted.fuel_instrumented))
  :named token_correspondence_FStar.Seq.Properties.sorted.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.head @u0 @x1 @x2) @x1))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.head))
  :named typing_FStar.Seq.Properties.head))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.sorted; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(123,8-123,14); use=FStar.Seq.Properties.fsti(123,8-123,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Properties.sorted @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((FStar.Seq.Properties.sorted @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.sorted))
  :named typing_FStar.Seq.Properties.sorted))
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
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; f : FStar.Seq.Properties.tot_ord a (FStar.Seq.Properties.tot_ord a)
(declare-fun x_a3eb6ef57f7868748473eafd3c17271a_1 () Term)
; binder_x_a3eb6ef57f7868748473eafd3c17271a_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_a3eb6ef57f7868748473eafd3c17271a_1
   (FStar.Seq.Properties.tot_ord x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_a3eb6ef57f7868748473eafd3c17271a_1))
; s : FStar.Seq.Base.seq a (FStar.Seq.Base.seq a)
(declare-fun x_28499ada6b76c01bb968c04683baf6df_2 () Term)
; binder_x_28499ada6b76c01bb968c04683baf6df_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_28499ada6b76c01bb968c04683baf6df_2
   (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
  :named binder_x_28499ada6b76c01bb968c04683baf6df_2))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Seq.Sorted.sorted_sorted_pred_lemma (Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Seq.Sorted.sorted_sorted_pred_lemma@tok () Term)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b9c56c29cc887e240d364f6c03116c76 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b9c56c29cc887e240d364f6c03116c76 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b9c56c29cc887e240d364f6c03116c76))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(68,2-73,79); use=FStar.Seq.Sorted.fst(73,8-73,32)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b9c56c29cc887e240d364f6c03116c76)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.Seq.Sorted.fst(71,2-73,79); use=FStar.Seq.Sorted.fst(73,8-73,32)
      ;; def=FStar.Seq.Sorted.fst(71,2-73,79); use=FStar.Seq.Sorted.fst(73,8-73,32)
      (Valid
       ;; def=FStar.Seq.Sorted.fst(71,2-73,79); use=FStar.Seq.Sorted.fst(73,8-73,32)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.Seq.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
        (FStar.Seq.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_28499ada6b76c01bb968c04683baf6df_2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b9c56c29cc887e240d364f6c03116c76))
    :qid refinement_interpretation_Tm_refine_b9c56c29cc887e240d364f6c03116c76))
  :named refinement_interpretation_Tm_refine_b9c56c29cc887e240d364f6c03116c76))
; haseq for Tm_refine_b9c56c29cc887e240d364f6c03116c76
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b9c56c29cc887e240d364f6c03116c76))
   (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_b9c56c29cc887e240d364f6c03116c76))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.Seq.Properties.sorted f s == true /\
;   (forall (pure_result: Prims.unit). FStar.Seq.Sorted.sorted_pred f s ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (FStar.Seq.Base.length s = 0 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(FStar.Seq.Base.length s = 0 = true) ==>
;         (forall (b: Prims.bool).
;             FStar.Seq.Base.length s = 0 == b ==>
;             (forall (k: Prims.pure_post Prims.unit).
;                 (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                 (FStar.Seq.Base.length s = 1 == true ==>
;                   (forall (any_result: Prims.unit). k any_result)) /\
;                 (~(FStar.Seq.Base.length s = 1 = true) ==>
;                   (forall (b: Prims.bool).
;                       FStar.Seq.Base.length s = 1 == b ==>
;                       FStar.Seq.Base.length s > 0 /\
;                       (forall (any_result: FStar.Seq.Base.seq a).
;                           s == any_result ==>
;                           (forall (any_result: FStar.Seq.Base.seq a).
;                               FStar.Seq.Properties.tail s == any_result ==>
;                               FStar.Seq.Base.length (FStar.Seq.Properties.tail s) <<
;                               FStar.Seq.Base.length s /\
;                               (forall (return_val:
;                                   s:
;                                   FStar.Seq.Base.seq a
;                                     {FStar.Seq.Base.length s << FStar.Seq.Base.length s}).
;                                   return_val == FStar.Seq.Properties.tail s ==>
;                                   FStar.Seq.Properties.tail s == return_val ==>
;                                   FStar.Seq.Properties.sorted f (FStar.Seq.Properties.tail s) ==
;                                   true /\
;                                   (forall (pure_result: Prims.unit).
;                                       FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Properties.tail s) ==>
;                                       FStar.Seq.Base.length s > 1 /\
;                                       (forall (any_result: FStar.Seq.Base.seq a).
;                                           s == any_result ==>
;                                           f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) /\
;                                           FStar.Seq.Sorted.sorted_pred f
;                                             (FStar.Seq.Properties.tail s) /\
;                                           (forall (pure_result: Prims.unit).
;                                               FStar.Seq.Sorted.sorted_pred f s ==> k pure_result))))
;                           ))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec sorted_sorted_pred_lemma’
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
   ;; def=FStar.Seq.Sorted.fst(71,2-73,79); use=FStar.Seq.Sorted.fst(71,2-73,79)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.Seq.Sorted.fst(69,18-69,41); use=FStar.Seq.Sorted.fst(71,2-73,79)
       (=
        (FStar.Seq.Properties.sorted
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_a3eb6ef57f7868748473eafd3c17271a_1
         x_28499ada6b76c01bb968c04683baf6df_2)
        (BoxBool true))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(71,2-73,79)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Seq.Sorted.fst(69,52-69,72); use=FStar.Seq.Sorted.fst(71,2-73,79)
           (or
            label_2
            ;; def=FStar.Seq.Sorted.fst(69,52-69,72); use=FStar.Seq.Sorted.fst(71,2-73,79)
            (Valid
             ;; def=FStar.Seq.Sorted.fst(69,52-69,72); use=FStar.Seq.Sorted.fst(71,2-73,79)
             (FStar.Seq.Sorted.sorted_pred
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_a3eb6ef57f7868748473eafd3c17271a_1
              x_28499ada6b76c01bb968c04683baf6df_2))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(71,2-73,79)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(71,2-73,79)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(71,2-73,79)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(71,2-73,79)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(71,2-73,79)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(71,2-73,79)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(71,2-73,79)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(71,2-73,79)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(71,2-73,79)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(71,2-73,79)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Sorted.fst(71,2-73,79)
         (and
          (implies
           ;; def=FStar.Seq.Sorted.fst(71,5-71,17); use=FStar.Seq.Sorted.fst(71,5-71,17)
           (=
            (Prims.op_Equality
             Prims.int
             (FStar.Seq.Base.length
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_28499ada6b76c01bb968c04683baf6df_2)
             (BoxInt 0))
            (BoxBool true))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Sorted.fst(71,2-73,79)
           (not
            ;; def=FStar.Seq.Sorted.fst(71,5-71,17); use=FStar.Seq.Sorted.fst(71,5-71,17)
            (=
             (Prims.op_Equality
              Prims.int
              (FStar.Seq.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_28499ada6b76c01bb968c04683baf6df_2)
              (BoxInt 0))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(71,2-73,79)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Seq.Sorted.fst(71,5-73,79); use=FStar.Seq.Sorted.fst(71,5-73,79)
               (=
                (Prims.op_Equality
                 Prims.int
                 (FStar.Seq.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_28499ada6b76c01bb968c04683baf6df_2)
                 (BoxInt 0))
                @x2))
              ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(71,2-73,79)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.pure_post U_zero Prims.unit))
                  ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(71,2-73,79)
                  (forall ((@x4 Term))
                   (! (implies
                     ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(71,2-73,79)
                     (Valid
                      ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(71,2-73,79)
                      (ApplyTT @x1 @x4))
                     ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(71,2-73,79)
                     (Valid
                      ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(71,2-73,79)
                      (ApplyTT @x3 @x4)))
                    :weight 0
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.7)))
                 ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Sorted.fst(71,2-73,79)
                 (and
                  (implies
                   ;; def=FStar.Seq.Sorted.fst(72,10-72,22); use=FStar.Seq.Sorted.fst(72,10-72,22)
                   (=
                    (Prims.op_Equality
                     Prims.int
                     (FStar.Seq.Base.length
                      U_zero
                      x_9cd1733a5204f989dbb2f01d5984df93_0
                      x_28499ada6b76c01bb968c04683baf6df_2)
                     (BoxInt 1))
                    (BoxBool true))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType @x4 Prims.unit)
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
                       (ApplyTT @x3 @x4)))
                     :qid @query.8)))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Sorted.fst(71,2-73,79)
                   (not
                    ;; def=FStar.Seq.Sorted.fst(72,10-72,22); use=FStar.Seq.Sorted.fst(72,10-72,22)
                    (=
                     (Prims.op_Equality
                      Prims.int
                      (FStar.Seq.Base.length
                       U_zero
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       x_28499ada6b76c01bb968c04683baf6df_2)
                      (BoxInt 1))
                     (BoxBool true)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(71,2-73,79)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.bool)
                       ;; def=FStar.Seq.Sorted.fst(72,10-73,79); use=FStar.Seq.Sorted.fst(72,10-73,79)
                       (=
                        (Prims.op_Equality
                         Prims.int
                         (FStar.Seq.Base.length
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_28499ada6b76c01bb968c04683baf6df_2)
                         (BoxInt 1))
                        @x4))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(71,2-73,79)
                      (and
                       ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(73,44-73,45)
                       (or
                        label_3
                        ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(73,44-73,45)
                        (>
                         (BoxInt_proj_0
                          (FStar.Seq.Base.length
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_28499ada6b76c01bb968c04683baf6df_2))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType
                            @x5
                            (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                           ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Sorted.fst(71,2-73,79)
                           (= x_28499ada6b76c01bb968c04683baf6df_2 @x5))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                              ;; def=FStar.Seq.Sorted.fst(68,2-73,79); use=FStar.Seq.Sorted.fst(71,2-73,79)
                              (=
                               (FStar.Seq.Properties.tail
                                U_zero
                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                x_28499ada6b76c01bb968c04683baf6df_2)
                               @x6))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(71,2-73,79)
                             (and
                              ;; def=FStar.Seq.Sorted.fst(71,2-73,79); use=FStar.Seq.Sorted.fst(73,38-73,46)
                              (or
                               label_4
                               ;; def=FStar.Seq.Sorted.fst(71,2-73,79); use=FStar.Seq.Sorted.fst(73,38-73,46)
                               (Valid
                                ;; def=FStar.Seq.Sorted.fst(71,2-73,79); use=FStar.Seq.Sorted.fst(73,38-73,46)
                                (Prims.precedes
                                 U_zero
                                 U_zero
                                 Prims.nat
                                 Prims.nat
                                 (FStar.Seq.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  (FStar.Seq.Properties.tail
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_28499ada6b76c01bb968c04683baf6df_2))
                                 (FStar.Seq.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_28499ada6b76c01bb968c04683baf6df_2))))
                              ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(71,2-73,79)
                              (forall ((@x7 Term))
                               (! (implies
                                 (and
                                  (HasType @x7 Tm_refine_b9c56c29cc887e240d364f6c03116c76)
                                  ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(71,2-73,79)
                                  (=
                                   @x7
                                   (FStar.Seq.Properties.tail
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_28499ada6b76c01bb968c04683baf6df_2))
                                  ;; def=FStar.Seq.Sorted.fst(68,2-73,46); use=FStar.Seq.Sorted.fst(71,2-73,79)
                                  (=
                                   (FStar.Seq.Properties.tail
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_28499ada6b76c01bb968c04683baf6df_2)
                                   @x7))
                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(73,8-73,32)
                                 (and
                                  ;; def=FStar.Seq.Sorted.fst(69,18-69,41); use=FStar.Seq.Sorted.fst(73,8-73,32)
                                  (or
                                   label_5
                                   ;; def=FStar.Seq.Sorted.fst(69,18-69,41); use=FStar.Seq.Sorted.fst(73,8-73,32)
                                   (=
                                    (FStar.Seq.Properties.sorted
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_a3eb6ef57f7868748473eafd3c17271a_1
                                     (FStar.Seq.Properties.tail
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_28499ada6b76c01bb968c04683baf6df_2))
                                    (BoxBool true)))
                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(73,8-73,32)
                                  (forall ((@x8 Term))
                                   (! (implies
                                     (and
                                      (HasType @x8 Prims.unit)
                                      ;; def=FStar.Seq.Sorted.fst(69,52-69,72); use=FStar.Seq.Sorted.fst(73,8-73,32)
                                      (Valid
                                       ;; def=FStar.Seq.Sorted.fst(69,52-69,72); use=FStar.Seq.Sorted.fst(73,8-73,32)
                                       (FStar.Seq.Sorted.sorted_pred
                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                        x_a3eb6ef57f7868748473eafd3c17271a_1
                                        (FStar.Seq.Properties.tail
                                         U_zero
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_28499ada6b76c01bb968c04683baf6df_2))))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(71,2-73,79)
                                     (and
                                      ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(73,77-73,78)
                                      (or
                                       label_6
                                       ;; def=FStar.Seq.Sorted.fst(54,10-54,22); use=FStar.Seq.Sorted.fst(73,77-73,78)
                                       (>
                                        (BoxInt_proj_0
                                         (FStar.Seq.Base.length
                                          U_zero
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          x_28499ada6b76c01bb968c04683baf6df_2))
                                        (BoxInt_proj_0 (BoxInt 1))))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(71,2-73,79)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x9
                                           (FStar.Seq.Base.seq
                                            U_zero
                                            x_9cd1733a5204f989dbb2f01d5984df93_0))
                                          ;; def=FStar.Seq.Sorted.fst(54,2-70,39); use=FStar.Seq.Sorted.fst(71,2-73,79)
                                          (= x_28499ada6b76c01bb968c04683baf6df_2 @x9))
                                         ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                         (and
                                          ;; def=FStar.Seq.Sorted.fst(55,19-55,44); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                          (or
                                           label_7
                                           ;; def=FStar.Seq.Sorted.fst(55,19-55,44); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                           (BoxBool_proj_0
                                            (ApplyTT
                                             (ApplyTT
                                              x_a3eb6ef57f7868748473eafd3c17271a_1
                                              (FStar.Seq.Base.index
                                               U_zero
                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                               x_28499ada6b76c01bb968c04683baf6df_2
                                               (BoxInt 0)))
                                             (FStar.Seq.Base.index
                                              U_zero
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_28499ada6b76c01bb968c04683baf6df_2
                                              (BoxInt 1)))))
                                          ;; def=FStar.Seq.Sorted.fst(55,48-55,73); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                          (or
                                           label_8
                                           ;; def=FStar.Seq.Sorted.fst(55,48-55,73); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                           (Valid
                                            ;; def=FStar.Seq.Sorted.fst(55,48-55,73); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                            (FStar.Seq.Sorted.sorted_pred
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             x_a3eb6ef57f7868748473eafd3c17271a_1
                                             (FStar.Seq.Properties.tail
                                              U_zero
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_28499ada6b76c01bb968c04683baf6df_2))))
                                          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                          (forall ((@x10 Term))
                                           (! (implies
                                             (and
                                              (HasType @x10 Prims.unit)
                                              ;; def=FStar.Seq.Sorted.fst(55,85-55,105); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                              (Valid
                                               ;; def=FStar.Seq.Sorted.fst(55,85-55,105); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                               (FStar.Seq.Sorted.sorted_pred
                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                x_a3eb6ef57f7868748473eafd3c17271a_1
                                                x_28499ada6b76c01bb968c04683baf6df_2)))
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                             (Valid
                                              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(73,49-73,71)
                                              (ApplyTT @x3 @x10)))
                                            :qid @query.15))))
                                        :qid @query.14))))
                                    :qid @query.13))))
                                :qid @query.12))))
                            :qid @query.11)))
                         :qid @query.10))))
                     :qid @query.9)))))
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

; QUERY ID: (FStar.Seq.Sorted.sorted_sorted_pred_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_592bbbfb03f00475b2975e126b7856d6 (Term Term Term) Term)
; haseq for Tm_refine_592bbbfb03f00475b2975e126b7856d6
;;; Fact-ids: Name FStar.Seq.Properties.replace_subseq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(255,52-255,84); use=FStar.Seq.Properties.fsti(255,52-255,84)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x0 @x1 @x2))))
    :qid haseqTm_refine_592bbbfb03f00475b2975e126b7856d6))
  :named haseqTm_refine_592bbbfb03f00475b2975e126b7856d6))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.replace_subseq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(255,52-255,84); use=FStar.Seq.Properties.fsti(255,52-255,84)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(255,59-255,65); use=FStar.Seq.Properties.fsti(255,59-255,65)
      (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(255,69-255,82); use=FStar.Seq.Properties.fsti(255,69-255,82)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_592bbbfb03f00475b2975e126b7856d6))
  :named refinement_interpretation_Tm_refine_592bbbfb03f00475b2975e126b7856d6))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.replace_subseq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(255,52-255,84); use=FStar.Seq.Properties.fsti(255,52-255,84)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_592bbbfb03f00475b2975e126b7856d6))
  :named refinement_kinding_Tm_refine_592bbbfb03f00475b2975e126b7856d6))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a)
;   (i: Prims.nat{i < FStar.Seq.Base.length s})
;   (j: Prims.nat{i <= j /\ j <= FStar.Seq.Base.length s})
;   (_: Prims.squash (FStar.Seq.Sorted.sorted_pred f s)).
;   (* - Could not prove post-condition *)
;   i <= j /\ j <= FStar.Seq.Base.length s ==> i <= j && j <= FStar.Seq.Base.length s
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Sorted.sorted_pred_slice_lemma’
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
   ;; def=FStar.Seq.Sorted.fst(75,0-81,82); use=FStar.Seq.Sorted.fst(75,0-81,82)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
       (HasType @x4 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x3 @x0 @x2))
       (HasType @x5 (Prims.squash (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2)))
       ;; def=FStar.Seq.Sorted.fst(80,8-80,14); use=FStar.Seq.Sorted.fst(81,78-81,79)
       (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4))
       ;; def=FStar.Seq.Sorted.fst(80,18-80,31); use=FStar.Seq.Sorted.fst(81,78-81,79)
       (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Seq.Sorted.fst(81,78-81,79)
      (and
       ;; def=FStar.Seq.Sorted.fst(80,2-80,3); use=FStar.Seq.Sorted.fst(81,78-81,79)
       (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x4)))
       ;; def=FStar.Seq.Sorted.fst(80,2-80,3); use=FStar.Seq.Sorted.fst(81,78-81,79)
       (or
        label_2
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x4 (FStar.Seq.Base.length U_zero @x0 @x2))))))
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

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_slice_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a)
;   (i: Prims.nat{i < FStar.Seq.Base.length s})
;   (j: Prims.nat{i <= j /\ j <= FStar.Seq.Base.length s}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Sorted.sorted_pred f s /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Base.slice s i j) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sorted_pred_slice_lemma’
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
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
       (HasType @x4 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x3 @x0 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Seq.Sorted.fst(81,18-81,38); use=FStar.Seq.Sorted.fst(82,41-82,43)
          (Valid
           ;; def=FStar.Seq.Sorted.fst(81,18-81,38); use=FStar.Seq.Sorted.fst(82,41-82,43)
           (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(82,41-82,43)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Seq.Sorted.fst(81,49-81,81); use=FStar.Seq.Sorted.fst(82,41-82,43)
              (or
               label_2
               ;; def=FStar.Seq.Sorted.fst(81,49-81,81); use=FStar.Seq.Sorted.fst(82,41-82,43)
               (Valid
                ;; def=FStar.Seq.Sorted.fst(81,49-81,81); use=FStar.Seq.Sorted.fst(82,41-82,43)
                (FStar.Seq.Sorted.sorted_pred @x0 @x1 (FStar.Seq.Base.slice U_zero @x0 @x2 @x3 @x4)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(82,41-82,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(82,41-82,43)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(82,41-82,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(82,41-82,43)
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

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_slice_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_b7201f78463185184a2bf3f5cd2eea4e (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(90,2-90,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
  :named refinement_kinding_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(90,2-90,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(90,2-90,7)
      (= (FStar.Seq.Properties.sorted U_zero @x2 @x3 @x4) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
  :named refinement_interpretation_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
; haseq for Tm_refine_b7201f78463185184a2bf3f5cd2eea4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(90,2-90,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2))))
    :qid haseqTm_refine_b7201f78463185184a2bf3f5cd2eea4e))
  :named haseqTm_refine_b7201f78463185184a2bf3f5cd2eea4e))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a)
;   (i: Prims.nat{i < FStar.Seq.Base.length s})
;   (j: Prims.nat{i <= j /\ j <= FStar.Seq.Base.length s})
;   (_: Prims.squash (FStar.Seq.Properties.sorted f s == true)).
;   (* - Could not prove post-condition *)
;   i <= j /\ j <= FStar.Seq.Base.length s ==> i <= j && j <= FStar.Seq.Base.length s
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Sorted.sorted_slice_lemma’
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
   ;; def=FStar.Seq.Sorted.fst(84,0-90,88); use=FStar.Seq.Sorted.fst(84,0-90,88)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
       (HasType @x4 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x3 @x0 @x2))
       (HasType @x5 (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2))
       ;; def=FStar.Seq.Sorted.fst(89,8-89,14); use=FStar.Seq.Sorted.fst(90,76-90,77)
       (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4))
       ;; def=FStar.Seq.Sorted.fst(89,18-89,31); use=FStar.Seq.Sorted.fst(90,76-90,77)
       (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
      ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Seq.Sorted.fst(90,76-90,77)
      (and
       ;; def=FStar.Seq.Sorted.fst(89,2-89,3); use=FStar.Seq.Sorted.fst(90,76-90,77)
       (or label_1 (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x4)))
       ;; def=FStar.Seq.Sorted.fst(89,2-89,3); use=FStar.Seq.Sorted.fst(90,76-90,77)
       (or
        label_2
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x4 (FStar.Seq.Base.length U_zero @x0 @x2))))))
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

; QUERY ID: (FStar.Seq.Sorted.sorted_slice_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a)
;   (i: Prims.nat{i < FStar.Seq.Base.length s})
;   (j: Prims.nat{i <= j /\ j <= FStar.Seq.Base.length s}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Properties.sorted f s == true /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Properties.sorted f (FStar.Seq.Base.slice s i j) == true ==> p pure_result) ==>
;     FStar.Seq.Properties.sorted f s == true /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Sorted.sorted_pred f s ==>
;         FStar.Seq.Sorted.sorted_pred f s /\
;         (forall (pure_result: Prims.unit).
;             FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Base.slice s i j) ==>
;             (i <= j /\ j <= FStar.Seq.Base.length s ==> i <= j && j <= FStar.Seq.Base.length s) /\
;             (forall (any_result: j: Prims.nat{i <= j /\ j <= FStar.Seq.Base.length s}).
;                 j == any_result ==>
;                 (forall (any_result: FStar.Seq.Base.seq a).
;                     FStar.Seq.Base.slice s i j == any_result ==>
;                     FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Base.slice s i j) /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.Seq.Properties.sorted f (FStar.Seq.Base.slice s i j) == true ==>
;                         p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sorted_slice_lemma’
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
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
       (HasType @x4 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x3 @x0 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(92,2-94,45)
          (= (FStar.Seq.Properties.sorted U_zero @x0 @x1 @x2) (BoxBool true))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(92,2-94,45)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.Seq.Sorted.fst(90,52-90,87); use=FStar.Seq.Sorted.fst(92,2-94,45)
              (or
               label_2
               ;; def=FStar.Seq.Sorted.fst(90,52-90,87); use=FStar.Seq.Sorted.fst(92,2-94,45)
               (=
                (FStar.Seq.Properties.sorted
                 U_zero
                 @x0
                 @x1
                 (FStar.Seq.Base.slice U_zero @x0 @x2 @x3 @x4))
                (BoxBool true))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(92,2-94,45)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(92,2-94,45)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(92,2-94,45)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(92,2-94,45)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(92,2-92,26)
         (and
          ;; def=FStar.Seq.Sorted.fst(69,18-69,41); use=FStar.Seq.Sorted.fst(92,2-92,26)
          (or
           label_3
           ;; def=FStar.Seq.Sorted.fst(69,18-69,41); use=FStar.Seq.Sorted.fst(92,2-92,26)
           (= (FStar.Seq.Properties.sorted U_zero @x0 @x1 @x2) (BoxBool true)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(92,2-92,26)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.unit)
              ;; def=FStar.Seq.Sorted.fst(69,52-69,72); use=FStar.Seq.Sorted.fst(92,2-92,26)
              (Valid
               ;; def=FStar.Seq.Sorted.fst(69,52-69,72); use=FStar.Seq.Sorted.fst(92,2-92,26)
               (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2)))
             ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(93,2-93,25)
             (and
              ;; def=FStar.Seq.Sorted.fst(81,18-81,38); use=FStar.Seq.Sorted.fst(93,2-93,25)
              (or
               label_4
               ;; def=FStar.Seq.Sorted.fst(81,18-81,38); use=FStar.Seq.Sorted.fst(93,2-93,25)
               (Valid
                ;; def=FStar.Seq.Sorted.fst(81,18-81,38); use=FStar.Seq.Sorted.fst(93,2-93,25)
                (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2)))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(93,2-93,25)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 Prims.unit)
                  ;; def=FStar.Seq.Sorted.fst(81,49-81,81); use=FStar.Seq.Sorted.fst(93,2-93,25)
                  (Valid
                   ;; def=FStar.Seq.Sorted.fst(81,49-81,81); use=FStar.Seq.Sorted.fst(93,2-93,25)
                   (FStar.Seq.Sorted.sorted_pred
                    @x0
                    @x1
                    (FStar.Seq.Base.slice U_zero @x0 @x2 @x3 @x4))))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(92,2-94,45)
                 (and
                  (implies
                   ;; def=FStar.Seq.Sorted.fst(89,8-89,31); use=FStar.Seq.Sorted.fst(94,43-94,44)
                   (and
                    ;; def=FStar.Seq.Sorted.fst(89,8-89,14); use=FStar.Seq.Sorted.fst(94,43-94,44)
                    (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4))
                    ;; def=FStar.Seq.Sorted.fst(89,18-89,31); use=FStar.Seq.Sorted.fst(94,43-94,44)
                    (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
                   ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Seq.Sorted.fst(94,43-94,44)
                   (and
                    ;; def=FStar.Seq.Sorted.fst(91,32-91,33); use=FStar.Seq.Sorted.fst(94,43-94,44)
                    (or label_5 (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x4)))
                    ;; def=FStar.Seq.Sorted.fst(91,32-91,33); use=FStar.Seq.Sorted.fst(94,43-94,44)
                    (or
                     label_6
                     (BoxBool_proj_0
                      (Prims.op_LessThanOrEqual @x4 (FStar.Seq.Base.length U_zero @x0 @x2))))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(92,2-94,45)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x3 @x0 @x2))
                      ;; def=FStar.Seq.Base.fsti(64,43-64,44); use=FStar.Seq.Sorted.fst(92,2-94,45)
                      (= @x4 @x8))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(92,2-94,45)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 (FStar.Seq.Base.seq U_zero @x0))
                         ;; def=FStar.Seq.Sorted.fst(33,2-94,45); use=FStar.Seq.Sorted.fst(92,2-94,45)
                         (= (FStar.Seq.Base.slice U_zero @x0 @x2 @x3 @x4) @x9))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(94,2-94,26)
                        (and
                         ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(94,2-94,26)
                         (or
                          label_7
                          ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(94,2-94,26)
                          (Valid
                           ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(94,2-94,26)
                           (FStar.Seq.Sorted.sorted_pred
                            @x0
                            @x1
                            (FStar.Seq.Base.slice U_zero @x0 @x2 @x3 @x4))))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(94,2-94,26)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 Prims.unit)
                             ;; def=FStar.Seq.Sorted.fst(34,46-34,69); use=FStar.Seq.Sorted.fst(94,2-94,26)
                             (=
                              (FStar.Seq.Properties.sorted
                               U_zero
                               @x0
                               @x1
                               (FStar.Seq.Base.slice U_zero @x0 @x2 @x3 @x4))
                              (BoxBool true)))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(94,2-94,26)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(94,2-94,26)
                             (ApplyTT @x5 @x10)))
                           :qid @query.7))))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.4))))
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

; QUERY ID: (FStar.Seq.Sorted.sorted_slice_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_b7201f78463185184a2bf3f5cd2eea4e (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(101,18-101,41); use=FStar.Seq.Sorted.fst(101,2-101,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
  :named refinement_kinding_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(101,18-101,41); use=FStar.Seq.Sorted.fst(101,2-101,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Sorted.fst(101,18-101,41); use=FStar.Seq.Sorted.fst(101,2-101,7)
      (= (FStar.Seq.Properties.sorted U_zero @x2 @x3 @x4) (BoxBool true))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
  :named refinement_interpretation_Tm_refine_b7201f78463185184a2bf3f5cd2eea4e))
; haseq for Tm_refine_b7201f78463185184a2bf3f5cd2eea4e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(101,18-101,41); use=FStar.Seq.Sorted.fst(101,2-101,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2))))
    :qid haseqTm_refine_b7201f78463185184a2bf3f5cd2eea4e))
  :named haseqTm_refine_b7201f78463185184a2bf3f5cd2eea4e))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a)
;   (i: Prims.nat{i < FStar.Seq.Base.length s})
;   (_: Prims.squash (FStar.Seq.Properties.sorted f s == true)).
;   (* - Could not prove post-condition *)
;   i < FStar.Seq.Base.length s ==> 0 <= i /\ i <= FStar.Seq.Base.length s
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Sorted.sorted_split_lemma’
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
   ;; def=FStar.Seq.Sorted.fst(96,0-102,90); use=FStar.Seq.Sorted.fst(96,0-102,90)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
       (HasType @x4 (Tm_refine_b7201f78463185184a2bf3f5cd2eea4e @x0 @x1 @x2))
       ;; def=FStar.Seq.Sorted.fst(100,8-100,20); use=FStar.Seq.Sorted.fst(102,35-102,36)
       (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
      ;; def=FStar.Seq.Properties.fsti(56,37-56,62); use=FStar.Seq.Sorted.fst(102,35-102,36)
      (and
       ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Sorted.fst(102,35-102,36)
       (or
        label_1
        ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Sorted.fst(102,35-102,36)
        (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3)))
       ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Sorted.fst(102,35-102,36)
       (or
        label_2
        ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Sorted.fst(102,35-102,36)
        (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))))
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

; QUERY ID: (FStar.Seq.Sorted.sorted_split_lemma, 1)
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
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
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
; Equation for FStar.Seq.Properties.split
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u0
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) @x3)
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (FStar.Seq.Base.length @u0 @x1 @x2))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.split))
  :named equation_FStar.Seq.Properties.split))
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
; haseq for Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2))))
    :qid haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Properties.fsti(56,38-56,44)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Properties.fsti(56,48-56,61)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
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
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (HasType
      (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.split))
  :named typing_FStar.Seq.Properties.split))
(push) ;; push{1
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



; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a)
;   (i: Prims.nat{i < FStar.Seq.Base.length s}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Properties.sorted f s == true /\
;     (forall (pure_result: Prims.unit).
;         (let s1, s2 = FStar.Seq.Properties.split s i in
;           FStar.Seq.Properties.sorted f s1 == true /\ FStar.Seq.Properties.sorted f s2 == true) ==>
;         p pure_result) ==>
;     0 < FStar.Seq.Base.length s /\
;     (forall (any_result: Prims.int).
;         0 == any_result ==>
;         (i < FStar.Seq.Base.length s ==> 0 <= i /\ i <= FStar.Seq.Base.length s) /\
;         (forall (any_result: i: Prims.nat{i < FStar.Seq.Base.length s}).
;             i == any_result ==>
;             FStar.Seq.Properties.sorted f s == true /\
;             (forall (pure_result: Prims.unit).
;                 FStar.Seq.Properties.sorted f (FStar.Seq.Base.slice s 0 i) == true ==>
;                 i <= FStar.Seq.Base.length s /\ FStar.Seq.Base.length s <= FStar.Seq.Base.length s /\
;                 (forall (return_val: j: Prims.nat{i <= j /\ j <= FStar.Seq.Base.length s}).
;                     return_val == FStar.Seq.Base.length s ==>
;                     FStar.Seq.Properties.sorted f s == true /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.Seq.Properties.sorted f
;                           (FStar.Seq.Base.slice s i (FStar.Seq.Base.length s)) ==
;                         true ==>
;                         p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sorted_split_lemma’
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
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Seq.Sorted.fst(101,18-101,41); use=FStar.Seq.Sorted.fst(104,2-105,40)
          (= (FStar.Seq.Properties.sorted U_zero @x0 @x1 @x2) (BoxBool true))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(104,2-105,40)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              (let ((@lb6 (FStar.Seq.Properties.split U_zero @x0 @x2 @x3)))
               ;; def=FStar.Seq.Sorted.fst(102,40-102,88); use=FStar.Seq.Sorted.fst(104,2-105,40)
               (and
                ;; def=FStar.Seq.Sorted.fst(102,40-102,62); use=FStar.Seq.Sorted.fst(104,2-105,40)
                (or
                 label_2
                 ;; def=FStar.Seq.Sorted.fst(102,40-102,62); use=FStar.Seq.Sorted.fst(104,2-105,40)
                 (=
                  (FStar.Seq.Properties.sorted
                   U_zero
                   @x0
                   @x1
                   (FStar.Pervasives.Native.Mktuple2_@_1 @lb6))
                  (BoxBool true)))
                ;; def=FStar.Seq.Sorted.fst(102,66-102,88); use=FStar.Seq.Sorted.fst(104,2-105,40)
                (or
                 label_3
                 ;; def=FStar.Seq.Sorted.fst(102,66-102,88); use=FStar.Seq.Sorted.fst(104,2-105,40)
                 (=
                  (FStar.Seq.Properties.sorted
                   U_zero
                   @x0
                   @x1
                   (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))
                  (BoxBool true))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(104,2-105,40)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(104,2-105,40)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(104,2-105,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(104,2-105,40)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(104,2-105,40)
         (and
          ;; def=FStar.Seq.Sorted.fst(88,8-88,20); use=FStar.Seq.Sorted.fst(104,28-104,29)
          (or
           label_4
           ;; def=FStar.Seq.Sorted.fst(88,8-88,20); use=FStar.Seq.Sorted.fst(104,28-104,29)
           (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(104,2-105,40)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.int)
              ;; def=FStar.Seq.Sorted.fst(88,2-104,29); use=FStar.Seq.Sorted.fst(104,2-105,40)
              (= (BoxInt 0) @x5))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(104,2-105,40)
             (and
              (implies
               ;; def=FStar.Seq.Sorted.fst(100,8-100,20); use=FStar.Seq.Sorted.fst(104,30-104,31)
               (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)))
               ;; def=FStar.Seq.Sorted.fst(89,8-89,31); use=FStar.Seq.Sorted.fst(104,30-104,31)
               (and
                ;; def=FStar.Seq.Sorted.fst(89,8-89,14); use=FStar.Seq.Sorted.fst(104,30-104,31)
                (or
                 label_5
                 ;; def=FStar.Seq.Sorted.fst(89,8-89,14); use=FStar.Seq.Sorted.fst(104,30-104,31)
                 (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3)))
                ;; def=FStar.Seq.Sorted.fst(89,18-89,31); use=FStar.Seq.Sorted.fst(104,30-104,31)
                (or
                 label_6
                 ;; def=FStar.Seq.Sorted.fst(89,18-89,31); use=FStar.Seq.Sorted.fst(104,30-104,31)
                 (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(104,2-105,40)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x2))
                  ;; def=FStar.Seq.Sorted.fst(89,2-103,31); use=FStar.Seq.Sorted.fst(104,2-105,40)
                  (= @x3 @x6))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(104,2-104,20)
                 (and
                  ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(104,2-104,20)
                  (or
                   label_7
                   ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(104,2-104,20)
                   (= (FStar.Seq.Properties.sorted U_zero @x0 @x1 @x2) (BoxBool true)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(104,2-104,20)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 Prims.unit)
                      ;; def=FStar.Seq.Sorted.fst(90,52-90,87); use=FStar.Seq.Sorted.fst(104,2-104,20)
                      (=
                       (FStar.Seq.Properties.sorted
                        U_zero
                        @x0
                        @x1
                        (FStar.Seq.Base.slice U_zero @x0 @x2 (BoxInt 0) @x3))
                       (BoxBool true)))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(104,2-105,40)
                     (and
                      ;; def=FStar.Seq.Sorted.fst(89,8-89,14); use=FStar.Seq.Sorted.fst(105,30-105,40)
                      (or
                       label_8
                       ;; def=FStar.Seq.Sorted.fst(89,8-89,14); use=FStar.Seq.Sorted.fst(105,30-105,40)
                       (<=
                        (BoxInt_proj_0 @x3)
                        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
                      ;; def=FStar.Seq.Sorted.fst(89,18-89,31); use=FStar.Seq.Sorted.fst(105,30-105,40)
                      (or
                       label_9
                       ;; def=FStar.Seq.Sorted.fst(89,18-89,31); use=FStar.Seq.Sorted.fst(105,30-105,40)
                       (<=
                        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(104,2-105,40)
                      (forall ((@x8 Term))
                       (! (implies
                         (and
                          (HasType @x8 (Tm_refine_592bbbfb03f00475b2975e126b7856d6 @x3 @x0 @x2))
                          ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(104,2-105,40)
                          (= @x8 (FStar.Seq.Base.length U_zero @x0 @x2)))
                         ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(105,2-105,20)
                         (and
                          ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(105,2-105,20)
                          (or
                           label_10
                           ;; def=FStar.Seq.Sorted.fst(90,18-90,41); use=FStar.Seq.Sorted.fst(105,2-105,20)
                           (= (FStar.Seq.Properties.sorted U_zero @x0 @x1 @x2) (BoxBool true)))
                          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(105,2-105,20)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.unit)
                              ;; def=FStar.Seq.Sorted.fst(90,52-90,87); use=FStar.Seq.Sorted.fst(105,2-105,20)
                              (=
                               (FStar.Seq.Properties.sorted
                                U_zero
                                @x0
                                @x1
                                (FStar.Seq.Base.slice
                                 U_zero
                                 @x0
                                 @x2
                                 @x3
                                 (FStar.Seq.Base.length U_zero @x0 @x2)))
                               (BoxBool true)))
                             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(105,2-105,20)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(105,2-105,20)
                              (ApplyTT @x4 @x9)))
                            :qid @query.7))))
                        :qid @query.6))))
                    :qid @query.5))))
                :qid @query.4))))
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

; QUERY ID: (FStar.Seq.Sorted.sorted_split_lemma, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Properties.last (Universe Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
; Equation for FStar.Seq.Properties.last
;;; Fact-ids: Name FStar.Seq.Properties.last; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(50,4-50,8); use=FStar.Seq.Properties.fsti(50,4-50,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.last @u0 @x1 @x2)
     (FStar.Seq.Base.index
      @u0
      @x1
      @x2
      (Prims.op_Subtraction (FStar.Seq.Base.length @u0 @x1 @x2) (BoxInt 1))))
    :pattern ((FStar.Seq.Properties.last @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.last))
  :named equation_FStar.Seq.Properties.last))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.last; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(50,4-50,8); use=FStar.Seq.Properties.fsti(50,4-50,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.last @u0 @x1 @x2) @x1))
    :pattern ((FStar.Seq.Properties.last @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.last))
  :named typing_FStar.Seq.Properties.last))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s1: FStar.Seq.Base.seq a)
;   (s2: FStar.Seq.Base.seq a).
;   (FStar.Seq.Sorted.sorted_pred f s1 /\ FStar.Seq.Sorted.sorted_pred f s2 ==>
;     FStar.Seq.Base.length s1 > 0 /\ FStar.Seq.Base.length s2 > 0 ==>
;     FStar.Seq.Base.length s1 > 0 /\
;     (forall (any_result: FStar.Seq.Base.seq a).
;         s1 == any_result ==>
;         (forall (any_result: a).
;             FStar.Seq.Properties.last s1 == any_result ==> FStar.Seq.Base.length s2 > 0))) /\
;   (forall (any_result: Prims.prop).
;       FStar.Seq.Sorted.sorted_pred f s1 /\ FStar.Seq.Sorted.sorted_pred f s2 /\
;       (FStar.Seq.Base.length s1 > 0 /\ FStar.Seq.Base.length s2 > 0 ==>
;         f (FStar.Seq.Properties.last s1) (FStar.Seq.Properties.head s2)) ==
;       any_result ==>
;       FStar.Seq.Sorted.sorted_pred f s1 /\ FStar.Seq.Sorted.sorted_pred f s2 ==>
;       FStar.Seq.Base.length s1 > 0 /\ FStar.Seq.Base.length s2 > 0 ==>
;       FStar.Seq.Base.length s1 > 0 /\
;       (forall (any_result: FStar.Seq.Base.seq a).
;           s1 == any_result ==>
;           (forall (any_result: a).
;               FStar.Seq.Properties.last s1 == any_result ==> FStar.Seq.Base.length s2 > 0)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Sorted.sorted_pred_append_lemma’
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
   ;; def=FStar.Seq.Sorted.fst(107,0-113,47); use=FStar.Seq.Sorted.fst(107,0-113,47)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.eqtype)
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(108,5-113,47)
      (and
       (implies
        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(112,19-112,123)
        (and
         ;; def=FStar.Seq.Sorted.fst(112,19-112,38); use=FStar.Seq.Sorted.fst(112,19-112,38)
         (Valid
          ;; def=FStar.Seq.Sorted.fst(112,19-112,38); use=FStar.Seq.Sorted.fst(112,19-112,38)
          (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
         ;; def=FStar.Seq.Sorted.fst(112,42-112,61); use=FStar.Seq.Sorted.fst(112,42-112,61)
         (Valid
          ;; def=FStar.Seq.Sorted.fst(112,42-112,61); use=FStar.Seq.Sorted.fst(112,42-112,61)
          (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x3))
         ;; def=FStar.Seq.Sorted.fst(112,66-112,79); use=FStar.Seq.Sorted.fst(112,66-112,79)
         (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))
         ;; def=FStar.Seq.Sorted.fst(112,83-112,96); use=FStar.Seq.Sorted.fst(112,83-112,96)
         (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x3)) (BoxInt_proj_0 (BoxInt 0))))
        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(112,65-112,123)
        (and
         ;; def=FStar.Seq.Properties.fsti(50,28-50,40); use=FStar.Seq.Sorted.fst(112,109-112,111)
         (or
          label_1
          ;; def=FStar.Seq.Properties.fsti(50,28-50,40); use=FStar.Seq.Sorted.fst(112,109-112,111)
          (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(112,65-112,123)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.Seq.Base.seq U_zero @x0))
             ;; def=FStar.Seq.Properties.fsti(50,20-50,21); use=FStar.Seq.Sorted.fst(112,65-112,123)
             (= @x2 @x4))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(112,65-112,123)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 @x0)
                ;; def=FStar.Seq.Sorted.fst(112,65-112,123); use=FStar.Seq.Sorted.fst(112,65-112,123)
                (= (FStar.Seq.Properties.last U_zero @x0 @x2) @x5))
               ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Sorted.fst(112,119-112,121)
               (or
                label_2
                ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Sorted.fst(112,119-112,121)
                (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x3)) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.2)))
           :qid @query.1))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(108,5-113,47)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=FStar.Seq.Sorted.fst(108,5-113,47)
           (=
            (Prims.l_and
             (Prims.l_and
              (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2)
              (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x3))
             (Prims.l_imp
              (Prims.l_and
               (Prims.b2t (Prims.op_GreaterThan (FStar.Seq.Base.length U_zero @x0 @x2) (BoxInt 0)))
               (Prims.b2t (Prims.op_GreaterThan (FStar.Seq.Base.length U_zero @x0 @x3) (BoxInt 0))))
              (Prims.b2t
               (ApplyTT
                (ApplyTT @x1 (FStar.Seq.Properties.last U_zero @x0 @x2))
                (FStar.Seq.Properties.head U_zero @x0 @x3)))))
            @x4)
           ;; def=FStar.Seq.Sorted.fst(112,19-112,38); use=FStar.Seq.Sorted.fst(113,13-113,46)
           (Valid
            ;; def=FStar.Seq.Sorted.fst(112,19-112,38); use=FStar.Seq.Sorted.fst(113,13-113,46)
            (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
           ;; def=FStar.Seq.Sorted.fst(112,42-112,61); use=FStar.Seq.Sorted.fst(113,13-113,46)
           (Valid
            ;; def=FStar.Seq.Sorted.fst(112,42-112,61); use=FStar.Seq.Sorted.fst(113,13-113,46)
            (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x3))
           ;; def=FStar.Seq.Sorted.fst(112,66-112,79); use=FStar.Seq.Sorted.fst(113,13-113,46)
           (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.Seq.Sorted.fst(112,83-112,96); use=FStar.Seq.Sorted.fst(113,13-113,46)
           (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x3)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(113,13-113,46)
          (and
           ;; def=FStar.Seq.Properties.fsti(50,28-50,40); use=FStar.Seq.Sorted.fst(112,109-112,111)
           (or
            label_3
            ;; def=FStar.Seq.Properties.fsti(50,28-50,40); use=FStar.Seq.Sorted.fst(113,13-113,46)
            (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(113,13-113,46)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
               ;; def=FStar.Seq.Properties.fsti(50,20-50,21); use=FStar.Seq.Sorted.fst(113,13-113,46)
               (= @x2 @x5))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(113,13-113,46)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 @x0)
                  ;; def=FStar.Seq.Sorted.fst(112,2-112,7); use=FStar.Seq.Sorted.fst(113,13-113,46)
                  (= (FStar.Seq.Properties.last U_zero @x0 @x2) @x6))
                 ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Sorted.fst(112,119-112,121)
                 (or
                  label_4
                  ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Sorted.fst(113,13-113,46)
                  (>
                   (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x3))
                   (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.5)))
             :qid @query.4))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_append_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
; haseq for Tm_refine_444061fd0bd0053c4f27fa233082c9ca
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
; Lemma: FStar.Seq.Base.lemma_index_app1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(150,11-150,49); use=FStar.Seq.Base.fsti(150,11-150,49)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app1))
  :named lemma_FStar.Seq.Base.lemma_index_app1))
; Lemma: FStar.Seq.Base.lemma_index_app2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(155,11-155,63); use=FStar.Seq.Base.fsti(155,11-155,63)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       @x3
       (Prims.op_Subtraction @x4 (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app2))
  :named lemma_FStar.Seq.Base.lemma_index_app2))
; Lemma: FStar.Seq.Base.lemma_len_append
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_append; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(124,11-124,58); use=FStar.Seq.Base.fsti(124,11-124,58)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
      (Prims.op_Addition (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_append))
  :named lemma_FStar.Seq.Base.lemma_len_append))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(153,63-153,88); use=FStar.Seq.Base.fsti(153,63-153,88)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Addition (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
      ;; def=FStar.Seq.Base.fsti(153,92-153,106); use=FStar.Seq.Base.fsti(153,92-153,106)
      (<= (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.append; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(58,4-58,10); use=FStar.Seq.Base.fsti(58,4-58,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.append @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.append))
  :named typing_FStar.Seq.Base.append))
(push) ;; push{1
(declare-fun label_20 () Bool)
(declare-fun label_19 () Bool)
(declare-fun label_18 () Bool)
(declare-fun label_17 () Bool)
(declare-fun label_16 () Bool)
(declare-fun label_15 () Bool)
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










(declare-fun Tm_refine_a8f57ff9ad8618af437b97677fe37aff (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(116,40-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named refinement_kinding_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(116,40-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Seq.Sorted.fst(114,41-125,30)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(114,41-125,30)
       (and
        ;; def=FStar.Seq.Sorted.fst(116,56-116,64); use=FStar.Seq.Sorted.fst(114,41-125,30)
        (<= (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x3))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(114,41-125,30)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.unit)
            ;; def=FStar.Seq.Sorted.fst(116,75-116,102); use=FStar.Seq.Sorted.fst(114,41-125,30)
            (BoxBool_proj_0
             (ApplyTT
              (ApplyTT @x4 (FStar.Seq.Base.index U_zero @x5 @x6 @x2))
              (FStar.Seq.Base.index U_zero @x5 @x6 @x3))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(114,41-125,30)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Seq.Sorted.fst(114,41-125,30)
            (= @x7 @x1)))
          :qid refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named refinement_interpretation_Tm_refine_a8f57ff9ad8618af437b97677fe37aff))
; haseq for Tm_refine_a8f57ff9ad8618af437b97677fe37aff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(116,40-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_a8f57ff9ad8618af437b97677fe37aff))
  :named haseqTm_refine_a8f57ff9ad8618af437b97677fe37aff))
; i: k: nat{k < length b} -> j: k: nat{k < length b}   -> Lemma (requires i <= j) (ensures f (index b i) (index b j))
(declare-fun Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 (Term Term Term) Term)
; kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(116,15-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named kinding_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(116,15-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x2 @x3 @x4)))
    :qid FStar.Seq.Sorted_pre_typing_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named FStar.Seq.Sorted_pre_typing_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(116,15-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Sorted.fst(116,15-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(114,41-125,30)
          (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x5))
          (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
          (HasType @x5 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_a8f57ff9ad8618af437b97677fe37aff @x4 @x5 @x3 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Sorted.fst(116,15-116,103); use=FStar.Seq.Sorted.fst(114,41-125,30)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_bfee24de0a02daebc80201253b983289 @x1 @x2))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x1 @x2 @x3)))
    :qid FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
  :named FStar.Seq.Sorted_interpretation_Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s1: FStar.Seq.Base.seq a)
;   (s2: FStar.Seq.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Sorted.sorted_pred f s1 /\ FStar.Seq.Sorted.sorted_pred f s2 /\
;     (FStar.Seq.Base.length s1 > 0 /\ FStar.Seq.Base.length s2 > 0 ==>
;       f (FStar.Seq.Properties.last s1) (FStar.Seq.Properties.head s2)) /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Base.append s1 s2) ==> p pure_result) ==>
;     (forall (b: FStar.Seq.Base.seq a).
;         FStar.Seq.Base.append s1 s2 == b ==>
;         (forall (i: k: Prims.nat{k < FStar.Seq.Base.length b})
;             (j: k: Prims.nat{k < FStar.Seq.Base.length b}).
;             (* - Could not prove post-condition *)
;             forall (p: Prims.pure_post Prims.unit).
;               i <= j /\
;               (forall (pure_result: Prims.unit).
;                   f (FStar.Seq.Base.index b i) (FStar.Seq.Base.index b j) ==> p pure_result) ==>
;               (forall (k: Prims.pure_post Prims.unit).
;                   (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;                   (i < FStar.Seq.Base.length s1 == true ==>
;                     (forall (k: Prims.pure_post Prims.unit).
;                         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                         (j < FStar.Seq.Base.length s1 == true ==>
;                           (i < FStar.Seq.Base.length b ==> i < FStar.Seq.Base.length s1) /\
;                           (forall (any_result: k: Prims.nat{k < FStar.Seq.Base.length b}).
;                               i == any_result ==>
;                               (forall (any_result: a).
;                                   FStar.Seq.Base.index s1 i == any_result ==>
;                                   (j < FStar.Seq.Base.length b ==> j < FStar.Seq.Base.length s1) /\
;                                   (forall (any_result: k: Prims.nat{k < FStar.Seq.Base.length b}).
;                                       j == any_result ==>
;                                       (forall (any_result: a).
;                                           FStar.Seq.Base.index s1 j == any_result ==>
;                                           (forall (any_result: Prims.bool).
;                                               f (FStar.Seq.Base.index s1 i)
;                                                 (FStar.Seq.Base.index s1 j) ==
;                                               any_result ==>
;                                               (forall (any_result: Prims.prop).
;                                                   f (FStar.Seq.Base.index s1 i)
;                                                     (FStar.Seq.Base.index s1 j) ==
;                                                   any_result ==>
;                                                   f (FStar.Seq.Base.index s1 i)
;                                                     (FStar.Seq.Base.index s1 j) /\
;                                                   (forall (pure_result: Prims.unit).
;                                                       f (FStar.Seq.Base.index s1 i)
;                                                         (FStar.Seq.Base.index s1 j) ==>
;                                                       k pure_result)))))))) /\
;                         (~(j < FStar.Seq.Base.length s1 = true) ==>
;                           (forall (b: Prims.bool).
;                               j < FStar.Seq.Base.length s1 == b ==>
;                               (i < FStar.Seq.Base.length b ==> i < FStar.Seq.Base.length s1) /\
;                               (forall (any_result: k: Prims.nat{k < FStar.Seq.Base.length b}).
;                                   i == any_result ==>
;                                   (forall (any_result: a).
;                                       FStar.Seq.Base.index s1 i == any_result ==>
;                                       FStar.Seq.Base.length s1 > 0 /\
;                                       (forall (any_result: FStar.Seq.Base.seq a).
;                                           s1 == any_result ==>
;                                           (forall (any_result: a).
;                                               FStar.Seq.Properties.last s1 == any_result ==>
;                                               (forall (any_result: Prims.bool).
;                                                   f (FStar.Seq.Base.index s1 i)
;                                                     (FStar.Seq.Properties.last s1) ==
;                                                   any_result ==>
;                                                   (forall (any_result: Prims.prop).
;                                                       f (FStar.Seq.Base.index s1 i)
;                                                         (FStar.Seq.Properties.last s1) ==
;                                                       any_result ==>
;                                                       f (FStar.Seq.Base.index s1 i)
;                                                         (FStar.Seq.Properties.last s1) /\
;                                                       (forall (pure_result: Prims.unit).
;                                                           f (FStar.Seq.Base.index s1 i)
;                                                             (FStar.Seq.Properties.last s1) ==>
;                                                           FStar.Seq.Base.length s2 > 0 /\
;                                                           (forall (any_result: FStar.Seq.Base.seq a)
;                                                             .
;                                                               s2 == any_result ==>
;                                                               (forall (any_result: a).
;                                                                   FStar.Seq.Properties.head s2 ==
;                                                                   any_result ==>
;                                                                   j - FStar.Seq.Base.length s1 >= 0 /\
;                                                                   j - FStar.Seq.Base.length s1 <
;                                                                   FStar.Seq.Base.length s2 /\
;                                                                   (forall (return_val:
;                                                                       i:
;                                                                       Prims.nat
;                                                                         { i <
;                                                                           FStar.Seq.Base.length s2 })
;                                                                     .
;                                                                       return_val ==
;                                                                       j - FStar.Seq.Base.length s1 ==>
;                                                                       (forall (any_result: a).
;                                                                           FStar.Seq.Base.index s2
;                                                                             (j -
;                                                                               FStar.Seq.Base.length s1
;                                                                               ) ==
;                                                                           any_result ==>
;                                                                           (forall (any_result:
;                                                                               Prims.bool).
;                                                                               f (FStar.Seq.Properties.head
;                                                                                     s2)
;                                                                                 (FStar.Seq.Base.index
;                                                                                     s2
;                                                                                     (j -
;                                                                                       FStar.Seq.Base.length
;                                                                                         s1)) ==
;                                                                               any_result ==>
;                                                                               (forall (any_result:
;                                                                                   Prims.prop).
;                                                                                   f (FStar.Seq.Properties.head
;                                                                                         s2)
;                                                                                     (FStar.Seq.Base.index
;                                                                                         s2
;                                                                                         (j -
;                                                                                           FStar.Seq.Base.length
;                                                                                             s1)) ==
;                                                                                   any_result ==>
;                                                                                   f (FStar.Seq.Properties.head
;                                                                                         s2)
;                                                                                     (FStar.Seq.Base.index
;                                                                                         s2
;                                                                                         (j -
;                                                                                           FStar.Seq.Base.length
;                                                                                             s1)) /\
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       f (FStar.Seq.Properties.head
;                                                                                             s2)
;                                                                                         (FStar.Seq.Base.index
;                                                                                             s2
;                                                                                             (j -
;                                                                                               FStar.Seq.Base.length
;                                                                                                 s1)) ==>
;                                                                                       k pure_result)
;                                                                               ))))))))))))))))) /\
;                   (~(i < FStar.Seq.Base.length s1 = true) ==>
;                     (forall (b: Prims.bool).
;                         i < FStar.Seq.Base.length s1 == b ==>
;                         j >= FStar.Seq.Base.length s1 /\
;                         (forall (pure_result: Prims.unit).
;                             j >= FStar.Seq.Base.length s1 ==>
;                             i - FStar.Seq.Base.length s1 >= 0 /\
;                             i - FStar.Seq.Base.length s1 < FStar.Seq.Base.length s2 /\
;                             (forall (return_val: i: Prims.nat{i < FStar.Seq.Base.length s2}).
;                                 return_val == i - FStar.Seq.Base.length s1 ==>
;                                 (forall (any_result: a).
;                                     FStar.Seq.Base.index s2 (i - FStar.Seq.Base.length s1) ==
;                                     any_result ==>
;                                     j - FStar.Seq.Base.length s1 >= 0 /\
;                                     j - FStar.Seq.Base.length s1 < FStar.Seq.Base.length s2 /\
;                                     (forall (return_val: i: Prims.nat{i < FStar.Seq.Base.length s2})
;                                       .
;                                         return_val == j - FStar.Seq.Base.length s1 ==>
;                                         (forall (any_result: a).
;                                             FStar.Seq.Base.index s2 (j - FStar.Seq.Base.length s1) ==
;                                             any_result ==>
;                                             (forall (any_result: Prims.bool).
;                                                 f (FStar.Seq.Base.index s2
;                                                       (i - FStar.Seq.Base.length s1))
;                                                   (FStar.Seq.Base.index s2
;                                                       (j - FStar.Seq.Base.length s1)) ==
;                                                 any_result ==>
;                                                 (forall (any_result: Prims.prop).
;                                                     f (FStar.Seq.Base.index s2
;                                                           (i - FStar.Seq.Base.length s1))
;                                                       (FStar.Seq.Base.index s2
;                                                           (j - FStar.Seq.Base.length s1)) ==
;                                                     any_result ==>
;                                                     f (FStar.Seq.Base.index s2
;                                                           (i - FStar.Seq.Base.length s1))
;                                                       (FStar.Seq.Base.index s2
;                                                           (j - FStar.Seq.Base.length s1)) /\
;                                                     (forall (pure_result: Prims.unit).
;                                                         f (FStar.Seq.Base.index s2
;                                                               (i - FStar.Seq.Base.length s1))
;                                                           (FStar.Seq.Base.index s2
;                                                               (j - FStar.Seq.Base.length s1)) ==>
;                                                         k pure_result)))))))))))) /\
;         (forall (any_result:
;             (
;                   i: k: Prims.nat{k < FStar.Seq.Base.length b} ->
;                   j: k: Prims.nat{k < FStar.Seq.Base.length b}
;                 -> FStar.Pervasives.Lemma (requires i <= j)
;                     (ensures f (FStar.Seq.Base.index b i) (FStar.Seq.Base.index b j))))
;             (pure_result: Prims.unit).
;             FStar.Seq.Sorted.sorted_pred f b ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sorted_pred_append_lemma’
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
       (HasType @x1 (FStar.Seq.Properties.tot_ord @x0))
       (HasType @x2 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Seq.Sorted.fst(112,19-112,38); use=FStar.Seq.Sorted.fst(114,41-125,30)
          (Valid
           ;; def=FStar.Seq.Sorted.fst(112,19-112,38); use=FStar.Seq.Sorted.fst(114,41-125,30)
           (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
          ;; def=FStar.Seq.Sorted.fst(112,42-112,61); use=FStar.Seq.Sorted.fst(114,41-125,30)
          (Valid
           ;; def=FStar.Seq.Sorted.fst(112,42-112,61); use=FStar.Seq.Sorted.fst(114,41-125,30)
           (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x3))
          ;; def=FStar.Seq.Sorted.fst(112,65-112,123); use=FStar.Seq.Sorted.fst(114,41-125,30)
          (implies
           ;; def=FStar.Seq.Sorted.fst(112,66-112,96); use=FStar.Seq.Sorted.fst(114,41-125,30)
           (and
            ;; def=FStar.Seq.Sorted.fst(112,66-112,79); use=FStar.Seq.Sorted.fst(114,41-125,30)
            (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.Seq.Sorted.fst(112,83-112,96); use=FStar.Seq.Sorted.fst(114,41-125,30)
            (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x3)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=FStar.Seq.Sorted.fst(112,101-112,122); use=FStar.Seq.Sorted.fst(114,41-125,30)
           (BoxBool_proj_0
            (ApplyTT
             (ApplyTT @x1 (FStar.Seq.Properties.last U_zero @x0 @x2))
             (FStar.Seq.Properties.head U_zero @x0 @x3))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(114,41-125,30)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Seq.Sorted.fst(113,13-113,46); use=FStar.Seq.Sorted.fst(114,41-125,30)
              (or
               label_2
               ;; def=FStar.Seq.Sorted.fst(113,13-113,46); use=FStar.Seq.Sorted.fst(114,41-125,30)
               (Valid
                ;; def=FStar.Seq.Sorted.fst(113,13-113,46); use=FStar.Seq.Sorted.fst(114,41-125,30)
                (FStar.Seq.Sorted.sorted_pred @x0 @x1 (FStar.Seq.Base.append U_zero @x0 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(114,41-125,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(114,41-125,30)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(114,41-125,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(114,41-125,30)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(114,41-125,30)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
             ;; def=FStar.Seq.Sorted.fst(115,6-115,22); use=FStar.Seq.Sorted.fst(115,6-115,22)
             (= (FStar.Seq.Base.append U_zero @x0 @x2 @x3) @x5))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(114,41-125,30)
            (and
             ;; def=FStar.Seq.Sorted.fst(114,41-125,30); use=FStar.Seq.Sorted.fst(114,41-125,30)
             (forall ((@x6 Term) (@x7 Term))
              (! (implies
                (and
                 (HasType @x6 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x5))
                 (HasType @x7 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x5)))
                ;; def=Prims.fst(373,4-373,44); use=FStar.Seq.Sorted.fst(114,41-125,30)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (Prims.pure_post U_zero Prims.unit))
                    ;; def=FStar.Seq.Sorted.fst(116,56-116,64); use=FStar.Seq.Sorted.fst(117,4-123,98)
                    (<= (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x7))
                    ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(117,4-123,98)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (or label_3 (HasType @x9 Prims.unit))
                        ;; def=FStar.Seq.Sorted.fst(116,75-116,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                        (or
                         label_4
                         ;; def=FStar.Seq.Sorted.fst(116,75-116,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                         (BoxBool_proj_0
                          (ApplyTT
                           (ApplyTT @x1 (FStar.Seq.Base.index U_zero @x0 @x5 @x6))
                           (FStar.Seq.Base.index U_zero @x0 @x5 @x7)))))
                       ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(117,4-123,98)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(117,4-123,98)
                        (ApplyTT @x8 @x9)))
                      :pattern
                       (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(117,4-123,98)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(117,4-123,98)
                         (ApplyTT @x8 @x9)))
                      :qid @query.6)))
                   ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(117,4-123,98)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (Prims.pure_post U_zero Prims.unit))
                       ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(117,4-123,98)
                       (forall ((@x10 Term))
                        (! (implies
                          ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(117,4-123,98)
                          (Valid
                           ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(117,4-123,98)
                           (ApplyTT @x8 @x10))
                          ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                           (ApplyTT @x9 @x10)))
                         :weight 0
                         :pattern ((ApplyTT @x9 @x10))
                         :qid @query.8)))
                      ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Sorted.fst(117,4-123,98)
                      (and
                       (implies
                        ;; def=FStar.Seq.Sorted.fst(117,7-117,20); use=FStar.Seq.Sorted.fst(117,7-117,20)
                        (=
                         (Prims.op_LessThan @x6 (FStar.Seq.Base.length U_zero @x0 @x2))
                         (BoxBool true))
                        ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(117,4-123,98)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 (Prims.pure_post U_zero Prims.unit))
                            ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(117,4-123,98)
                            (forall ((@x11 Term))
                             (! (implies
                               ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(117,4-123,98)
                               (Valid
                                ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                (ApplyTT @x9 @x11))
                               ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                               (Valid
                                ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                (ApplyTT @x10 @x11)))
                              :weight 0
                              :pattern ((ApplyTT @x10 @x11))
                              :qid @query.10)))
                           ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Sorted.fst(117,4-123,98)
                           (and
                            (implies
                             ;; def=FStar.Seq.Sorted.fst(118,9-118,22); use=FStar.Seq.Sorted.fst(118,9-118,22)
                             (=
                              (Prims.op_LessThan @x7 (FStar.Seq.Base.length U_zero @x0 @x2))
                              (BoxBool true))
                             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                             (and
                              (implies
                               ;; def=FStar.Seq.Sorted.fst(116,22-116,34); use=FStar.Seq.Sorted.fst(119,28-119,29)
                               (<
                                (BoxInt_proj_0 @x6)
                                (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(119,28-119,29)
                               (or
                                label_5
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(119,28-119,29)
                                (<
                                 (BoxInt_proj_0 @x6)
                                 (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)))))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x5))
                                  ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                  (= @x6 @x11))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 @x0)
                                     ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                     (= (FStar.Seq.Base.index U_zero @x0 @x2 @x6) @x12))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                    (and
                                     (implies
                                      ;; def=FStar.Seq.Sorted.fst(116,22-116,34); use=FStar.Seq.Sorted.fst(119,41-119,42)
                                      (<
                                       (BoxInt_proj_0 @x7)
                                       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))
                                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(119,41-119,42)
                                      (or
                                       label_6
                                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(119,41-119,42)
                                       (<
                                        (BoxInt_proj_0 @x7)
                                        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x13
                                          (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x5))
                                         ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                         (= @x7 @x13))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 @x0)
                                            ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                            (= (FStar.Seq.Base.index U_zero @x0 @x2 @x7) @x14))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType @x15 Prims.bool)
                                               ;; def=Prims.fst(165,9-165,10); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                               (=
                                                (ApplyTT
                                                 (ApplyTT
                                                  @x1
                                                  (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                 (FStar.Seq.Base.index U_zero @x0 @x2 @x7))
                                                @x15))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x16 Prims.prop)
                                                  ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                  (=
                                                   (Prims.b2t
                                                    (ApplyTT
                                                     (ApplyTT
                                                      @x1
                                                      (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                     (FStar.Seq.Base.index U_zero @x0 @x2 @x7)))
                                                   @x16))
                                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(119,8-119,14)
                                                 (and
                                                  ;; def=FStar.Seq.Sorted.fst(119,15-119,44); use=FStar.Seq.Sorted.fst(119,8-119,14)
                                                  (or
                                                   label_7
                                                   ;; def=FStar.Seq.Sorted.fst(119,15-119,44); use=FStar.Seq.Sorted.fst(119,8-119,14)
                                                   (BoxBool_proj_0
                                                    (ApplyTT
                                                     (ApplyTT
                                                      @x1
                                                      (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                     (FStar.Seq.Base.index U_zero @x0 @x2 @x7))))
                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(119,8-119,14)
                                                  (forall ((@x17 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x17 Prims.unit)
                                                      ;; def=FStar.Seq.Sorted.fst(119,15-119,44); use=FStar.Seq.Sorted.fst(119,8-119,14)
                                                      (BoxBool_proj_0
                                                       (ApplyTT
                                                        (ApplyTT
                                                         @x1
                                                         (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                        (FStar.Seq.Base.index U_zero @x0 @x2 @x7))))
                                                     ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(119,8-119,14)
                                                     (Valid
                                                      ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(119,8-119,14)
                                                      (ApplyTT @x10 @x17)))
                                                    :qid @query.17))))
                                                :qid @query.16)))
                                             :qid @query.15)))
                                          :qid @query.14)))
                                       :qid @query.13))))
                                   :qid @query.12)))
                                :qid @query.11))))
                            (implies
                             ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Sorted.fst(117,4-123,98)
                             (not
                              ;; def=FStar.Seq.Sorted.fst(118,9-118,22); use=FStar.Seq.Sorted.fst(118,9-118,22)
                              (=
                               (Prims.op_LessThan @x7 (FStar.Seq.Base.length U_zero @x0 @x2))
                               (BoxBool true)))
                             ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(117,4-123,98)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 Prims.bool)
                                 ;; def=FStar.Seq.Sorted.fst(118,9-121,93); use=FStar.Seq.Sorted.fst(118,9-121,93)
                                 (=
                                  (Prims.op_LessThan @x7 (FStar.Seq.Base.length U_zero @x0 @x2))
                                  @x11))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                (and
                                 (implies
                                  ;; def=FStar.Seq.Sorted.fst(116,22-116,34); use=FStar.Seq.Sorted.fst(121,29-121,30)
                                  (<
                                   (BoxInt_proj_0 @x6)
                                   (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))
                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(121,29-121,30)
                                  (or
                                   label_8
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(121,29-121,30)
                                   (<
                                    (BoxInt_proj_0 @x6)
                                    (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2)))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x12
                                      (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x5))
                                     ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                     (= @x6 @x12))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (and
                                        (HasType @x13 @x0)
                                        ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                        (= (FStar.Seq.Base.index U_zero @x0 @x2 @x6) @x13))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                       (and
                                        ;; def=FStar.Seq.Properties.fsti(50,28-50,40); use=FStar.Seq.Sorted.fst(121,38-121,40)
                                        (or
                                         label_9
                                         ;; def=FStar.Seq.Properties.fsti(50,28-50,40); use=FStar.Seq.Sorted.fst(121,38-121,40)
                                         (>
                                          (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))
                                          (BoxInt_proj_0 (BoxInt 0))))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 (FStar.Seq.Base.seq U_zero @x0))
                                            ;; def=FStar.Seq.Properties.fsti(50,20-50,21); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                            (= @x2 @x14))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType @x15 @x0)
                                               ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                               (= (FStar.Seq.Properties.last U_zero @x0 @x2) @x15))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x16 Prims.bool)
                                                  ;; def=Prims.fst(165,9-165,10); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                  (=
                                                   (ApplyTT
                                                    (ApplyTT
                                                     @x1
                                                     (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                    (FStar.Seq.Properties.last U_zero @x0 @x2))
                                                   @x16))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                 (forall ((@x17 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x17 Prims.prop)
                                                     ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                     (=
                                                      (Prims.b2t
                                                       (ApplyTT
                                                        (ApplyTT
                                                         @x1
                                                         (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                        (FStar.Seq.Properties.last U_zero @x0 @x2)))
                                                      @x17))
                                                    ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(121,9-121,15)
                                                    (and
                                                     ;; def=FStar.Seq.Sorted.fst(121,16-121,42); use=FStar.Seq.Sorted.fst(121,9-121,15)
                                                     (or
                                                      label_10
                                                      ;; def=FStar.Seq.Sorted.fst(121,16-121,42); use=FStar.Seq.Sorted.fst(121,9-121,15)
                                                      (BoxBool_proj_0
                                                       (ApplyTT
                                                        (ApplyTT
                                                         @x1
                                                         (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                        (FStar.Seq.Properties.last U_zero @x0 @x2))))
                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(121,9-121,15)
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x18 Prims.unit)
                                                         ;; def=FStar.Seq.Sorted.fst(121,16-121,42); use=FStar.Seq.Sorted.fst(121,9-121,15)
                                                         (BoxBool_proj_0
                                                          (ApplyTT
                                                           (ApplyTT
                                                            @x1
                                                            (FStar.Seq.Base.index U_zero @x0 @x2 @x6))
                                                           (FStar.Seq.Properties.last U_zero @x0 @x2))))
                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                        (and
                                                         ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Sorted.fst(121,61-121,63)
                                                         (or
                                                          label_11
                                                          ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Sorted.fst(121,61-121,63)
                                                          (>
                                                           (BoxInt_proj_0
                                                            (FStar.Seq.Base.length U_zero @x0 @x3))
                                                           (BoxInt_proj_0 (BoxInt 0))))
                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                         (forall ((@x19 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x19
                                                              (FStar.Seq.Base.seq U_zero @x0))
                                                             ;; def=FStar.Seq.Properties.fsti(40,20-40,21); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                             (= @x3 @x19))
                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                            (forall ((@x20 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x20 @x0)
                                                                ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                (=
                                                                 (FStar.Seq.Properties.head
                                                                  U_zero
                                                                  @x0
                                                                  @x3)
                                                                 @x20))
                                                               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                               (and
                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(121,75-121,90)
                                                                (or
                                                                 label_12
                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(121,75-121,90)
                                                                 (>=
                                                                  (BoxInt_proj_0
                                                                   (Prims.op_Subtraction
                                                                    @x7
                                                                    (FStar.Seq.Base.length
                                                                     U_zero
                                                                     @x0
                                                                     @x2)))
                                                                  (BoxInt_proj_0 (BoxInt 0))))
                                                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(121,75-121,90)
                                                                (or
                                                                 label_13
                                                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(121,75-121,90)
                                                                 (<
                                                                  (BoxInt_proj_0
                                                                   (Prims.op_Subtraction
                                                                    @x7
                                                                    (FStar.Seq.Base.length
                                                                     U_zero
                                                                     @x0
                                                                     @x2)))
                                                                  (BoxInt_proj_0
                                                                   (FStar.Seq.Base.length
                                                                    U_zero
                                                                    @x0
                                                                    @x3))))
                                                                ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                (forall ((@x21 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x21
                                                                     (Tm_refine_bfee24de0a02daebc80201253b983289
                                                                      @x0
                                                                      @x3))
                                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                    (=
                                                                     @x21
                                                                     (Prims.op_Subtraction
                                                                      @x7
                                                                      (FStar.Seq.Base.length
                                                                       U_zero
                                                                       @x0
                                                                       @x2))))
                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                   (forall ((@x22 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x22 @x0)
                                                                       ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                       (=
                                                                        (FStar.Seq.Base.index
                                                                         U_zero
                                                                         @x0
                                                                         @x3
                                                                         (Prims.op_Subtraction
                                                                          @x7
                                                                          (FStar.Seq.Base.length
                                                                           U_zero
                                                                           @x0
                                                                           @x2)))
                                                                        @x22))
                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                      (forall ((@x23 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType @x23 Prims.bool)
                                                                          ;; def=Prims.fst(165,9-165,10); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                          (=
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             @x1
                                                                             (FStar.Seq.Properties.head
                                                                              U_zero
                                                                              @x0
                                                                              @x3))
                                                                            (FStar.Seq.Base.index
                                                                             U_zero
                                                                             @x0
                                                                             @x3
                                                                             (Prims.op_Subtraction
                                                                              @x7
                                                                              (FStar.Seq.Base.length
                                                                               U_zero
                                                                               @x0
                                                                               @x2))))
                                                                           @x23))
                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                         (forall ((@x24 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x24
                                                                              Prims.prop)
                                                                             ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                                             (=
                                                                              (Prims.b2t
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 @x1
                                                                                 (FStar.Seq.Properties.head
                                                                                  U_zero
                                                                                  @x0
                                                                                  @x3))
                                                                                (FStar.Seq.Base.index
                                                                                 U_zero
                                                                                 @x0
                                                                                 @x3
                                                                                 (Prims.op_Subtraction
                                                                                  @x7
                                                                                  (FStar.Seq.Base.length
                                                                                   U_zero
                                                                                   @x0
                                                                                   @x2)))))
                                                                              @x24))
                                                                            ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(121,45-121,51)
                                                                            (and
                                                                             ;; def=FStar.Seq.Sorted.fst(121,52-121,92); use=FStar.Seq.Sorted.fst(121,45-121,51)
                                                                             (or
                                                                              label_14
                                                                              ;; def=FStar.Seq.Sorted.fst(121,52-121,92); use=FStar.Seq.Sorted.fst(121,45-121,51)
                                                                              (BoxBool_proj_0
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 @x1
                                                                                 (FStar.Seq.Properties.head
                                                                                  U_zero
                                                                                  @x0
                                                                                  @x3))
                                                                                (FStar.Seq.Base.index
                                                                                 U_zero
                                                                                 @x0
                                                                                 @x3
                                                                                 (Prims.op_Subtraction
                                                                                  @x7
                                                                                  (FStar.Seq.Base.length
                                                                                   U_zero
                                                                                   @x0
                                                                                   @x2))))))
                                                                             ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(121,45-121,51)
                                                                             (forall ((@x25 Term))
                                                                              (! (implies
                                                                                (and
                                                                                 (HasType
                                                                                  @x25
                                                                                  Prims.unit)
                                                                                 ;; def=FStar.Seq.Sorted.fst(121,52-121,92); use=FStar.Seq.Sorted.fst(121,45-121,51)
                                                                                 (BoxBool_proj_0
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    @x1
                                                                                    (FStar.Seq.Properties.head
                                                                                     U_zero
                                                                                     @x0
                                                                                     @x3))
                                                                                   (FStar.Seq.Base.index
                                                                                    U_zero
                                                                                    @x0
                                                                                    @x3
                                                                                    (Prims.op_Subtraction
                                                                                     @x7
                                                                                     (FStar.Seq.Base.length
                                                                                      U_zero
                                                                                      @x0
                                                                                      @x2))))))
                                                                                ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(121,45-121,51)
                                                                                (Valid
                                                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(121,45-121,51)
                                                                                 (ApplyTT @x10 @x25)))
                                                                               :qid @query.32))))
                                                                           :qid @query.31)))
                                                                        :qid @query.30)))
                                                                     :qid @query.29)))
                                                                  :qid @query.28))))
                                                              :qid @query.27)))
                                                           :qid @query.26))))
                                                       :qid @query.25))))
                                                   :qid @query.24)))
                                                :qid @query.23)))
                                             :qid @query.22)))
                                          :qid @query.21))))
                                      :qid @query.20)))
                                   :qid @query.19))))
                               :qid @query.18)))))
                          :qid @query.9)))
                       (implies
                        ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Sorted.fst(117,4-123,98)
                        (not
                         ;; def=FStar.Seq.Sorted.fst(117,7-117,20); use=FStar.Seq.Sorted.fst(117,7-117,20)
                         (=
                          (Prims.op_LessThan @x6 (FStar.Seq.Base.length U_zero @x0 @x2))
                          (BoxBool true)))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(117,4-123,98)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.bool)
                            ;; def=FStar.Seq.Sorted.fst(117,7-123,98); use=FStar.Seq.Sorted.fst(117,7-123,98)
                            (= (Prims.op_LessThan @x6 (FStar.Seq.Base.length U_zero @x0 @x2)) @x10))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(123,7-123,13)
                           (and
                            ;; def=FStar.Seq.Sorted.fst(123,14-123,30); use=FStar.Seq.Sorted.fst(123,7-123,13)
                            (or
                             label_15
                             ;; def=FStar.Seq.Sorted.fst(123,14-123,30); use=FStar.Seq.Sorted.fst(123,7-123,13)
                             (>=
                              (BoxInt_proj_0 @x7)
                              (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(123,7-123,13)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 Prims.unit)
                                ;; def=FStar.Seq.Sorted.fst(123,14-123,30); use=FStar.Seq.Sorted.fst(123,7-123,13)
                                (>=
                                 (BoxInt_proj_0 @x7)
                                 (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x2))))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                               (and
                                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(123,53-123,68)
                                (or
                                 label_16
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(123,53-123,68)
                                 (>=
                                  (BoxInt_proj_0
                                   (Prims.op_Subtraction @x6 (FStar.Seq.Base.length U_zero @x0 @x2)))
                                  (BoxInt_proj_0 (BoxInt 0))))
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(123,53-123,68)
                                (or
                                 label_17
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(123,53-123,68)
                                 (<
                                  (BoxInt_proj_0
                                   (Prims.op_Subtraction @x6 (FStar.Seq.Base.length U_zero @x0 @x2)))
                                  (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x3))))
                                ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                (forall ((@x12 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x12
                                     (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x3))
                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                    (=
                                     @x12
                                     (Prims.op_Subtraction
                                      @x6
                                      (FStar.Seq.Base.length U_zero @x0 @x2))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType @x13 @x0)
                                       ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                       (=
                                        (FStar.Seq.Base.index
                                         U_zero
                                         @x0
                                         @x3
                                         (Prims.op_Subtraction
                                          @x6
                                          (FStar.Seq.Base.length U_zero @x0 @x2)))
                                        @x13))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                      (and
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(123,80-123,95)
                                       (or
                                        label_18
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Sorted.fst(123,80-123,95)
                                        (>=
                                         (BoxInt_proj_0
                                          (Prims.op_Subtraction
                                           @x7
                                           (FStar.Seq.Base.length U_zero @x0 @x2)))
                                         (BoxInt_proj_0 (BoxInt 0))))
                                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(123,80-123,95)
                                       (or
                                        label_19
                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(123,80-123,95)
                                        (<
                                         (BoxInt_proj_0
                                          (Prims.op_Subtraction
                                           @x7
                                           (FStar.Seq.Base.length U_zero @x0 @x2)))
                                         (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x3))))
                                       ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x14
                                            (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x3))
                                           ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                           (=
                                            @x14
                                            (Prims.op_Subtraction
                                             @x7
                                             (FStar.Seq.Base.length U_zero @x0 @x2))))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                          (forall ((@x15 Term))
                                           (! (implies
                                             (and
                                              (HasType @x15 @x0)
                                              ;; def=FStar.Seq.Sorted.fst(117,4-123,98); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                              (=
                                               (FStar.Seq.Base.index
                                                U_zero
                                                @x0
                                                @x3
                                                (Prims.op_Subtraction
                                                 @x7
                                                 (FStar.Seq.Base.length U_zero @x0 @x2)))
                                               @x15))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                             (forall ((@x16 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x16 Prims.bool)
                                                 ;; def=Prims.fst(165,9-165,10); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                 (=
                                                  (ApplyTT
                                                   (ApplyTT
                                                    @x1
                                                    (FStar.Seq.Base.index
                                                     U_zero
                                                     @x0
                                                     @x3
                                                     (Prims.op_Subtraction
                                                      @x6
                                                      (FStar.Seq.Base.length U_zero @x0 @x2))))
                                                   (FStar.Seq.Base.index
                                                    U_zero
                                                    @x0
                                                    @x3
                                                    (Prims.op_Subtraction
                                                     @x7
                                                     (FStar.Seq.Base.length U_zero @x0 @x2))))
                                                  @x16))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                (forall ((@x17 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x17 Prims.prop)
                                                    ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Sorted.fst(117,4-123,98)
                                                    (=
                                                     (Prims.b2t
                                                      (ApplyTT
                                                       (ApplyTT
                                                        @x1
                                                        (FStar.Seq.Base.index
                                                         U_zero
                                                         @x0
                                                         @x3
                                                         (Prims.op_Subtraction
                                                          @x6
                                                          (FStar.Seq.Base.length U_zero @x0 @x2))))
                                                       (FStar.Seq.Base.index
                                                        U_zero
                                                        @x0
                                                        @x3
                                                        (Prims.op_Subtraction
                                                         @x7
                                                         (FStar.Seq.Base.length U_zero @x0 @x2)))))
                                                     @x17))
                                                   ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(123,33-123,39)
                                                   (and
                                                    ;; def=FStar.Seq.Sorted.fst(123,40-123,97); use=FStar.Seq.Sorted.fst(123,33-123,39)
                                                    (or
                                                     label_20
                                                     ;; def=FStar.Seq.Sorted.fst(123,40-123,97); use=FStar.Seq.Sorted.fst(123,33-123,39)
                                                     (BoxBool_proj_0
                                                      (ApplyTT
                                                       (ApplyTT
                                                        @x1
                                                        (FStar.Seq.Base.index
                                                         U_zero
                                                         @x0
                                                         @x3
                                                         (Prims.op_Subtraction
                                                          @x6
                                                          (FStar.Seq.Base.length U_zero @x0 @x2))))
                                                       (FStar.Seq.Base.index
                                                        U_zero
                                                        @x0
                                                        @x3
                                                        (Prims.op_Subtraction
                                                         @x7
                                                         (FStar.Seq.Base.length U_zero @x0 @x2))))))
                                                    ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(123,33-123,39)
                                                    (forall ((@x18 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x18 Prims.unit)
                                                        ;; def=FStar.Seq.Sorted.fst(123,40-123,97); use=FStar.Seq.Sorted.fst(123,33-123,39)
                                                        (BoxBool_proj_0
                                                         (ApplyTT
                                                          (ApplyTT
                                                           @x1
                                                           (FStar.Seq.Base.index
                                                            U_zero
                                                            @x0
                                                            @x3
                                                            (Prims.op_Subtraction
                                                             @x6
                                                             (FStar.Seq.Base.length U_zero @x0 @x2))))
                                                          (FStar.Seq.Base.index
                                                           U_zero
                                                           @x0
                                                           @x3
                                                           (Prims.op_Subtraction
                                                            @x7
                                                            (FStar.Seq.Base.length U_zero @x0 @x2))))))
                                                       ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(123,33-123,39)
                                                       (Valid
                                                        ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(123,33-123,39)
                                                        (ApplyTT @x9 @x18)))
                                                      :qid @query.41))))
                                                  :qid @query.40)))
                                               :qid @query.39)))
                                            :qid @query.38)))
                                         :qid @query.37))))
                                     :qid @query.36)))
                                  :qid @query.35))))
                              :qid @query.34))))
                          :qid @query.33)))))
                     :qid @query.7)))
                  :qid @query.5)))
               :qid @query.4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(114,41-125,30)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 (Tm_arrow_f2e0d1b462e720956d3adeb25d22d5b8 @x0 @x5 @x1))
                ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(125,2-125,19)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 Prims.unit)
                    ;; def=FStar.Seq.Sorted.fst(45,10-45,30); use=FStar.Seq.Sorted.fst(125,2-125,19)
                    (Valid
                     ;; def=FStar.Seq.Sorted.fst(45,10-45,30); use=FStar.Seq.Sorted.fst(125,2-125,19)
                     (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x5)))
                   ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(125,2-125,19)
                   (Valid
                    ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(125,2-125,19)
                    (ApplyTT @x4 @x7)))
                  :qid @query.43)))
               :qid @query.42))))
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
(echo "label_20")
(echo "label_19")
(echo "label_18")
(echo "label_17")
(echo "label_16")
(echo "label_15")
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

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_append_lemma, 2)
; STATUS: unsat
