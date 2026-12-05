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

(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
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
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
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
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a01e88865b4bbd2f0a4bcb261b6760a8 (Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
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
;;; Fact-ids: Name FStar.Seq.Base.empty; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(46,26-46,49); use=FStar.Seq.Base.fsti(46,26-46,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
  :named refinement_kinding_Tm_refine_0ce91af3d6762ea7d913b870f9e33a01))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9d66f4024b4d68a20c027440b979f12e (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(26,2-26,23); use=FStar.Seq.Sorted.fst(28,4-28,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
  :named refinement_kinding_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(26,2-26,23); use=FStar.Seq.Sorted.fst(28,4-28,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero @x2))
      ;; def=FStar.Seq.Sorted.fst(26,10-26,22); use=FStar.Seq.Sorted.fst(28,4-28,20)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x2 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x2)))
    :qid refinement_interpretation_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
  :named refinement_interpretation_Tm_refine_9d66f4024b4d68a20c027440b979f12e))
; haseq for Tm_refine_9d66f4024b4d68a20c027440b979f12e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(26,2-26,23); use=FStar.Seq.Sorted.fst(28,4-28,20)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0))))
    :qid haseqTm_refine_9d66f4024b4d68a20c027440b979f12e))
  :named haseqTm_refine_9d66f4024b4d68a20c027440b979f12e))
; Encoding query formula : forall (a: Prims.eqtype)
;   (f: FStar.Seq.Properties.tot_ord a)
;   (s: FStar.Seq.Base.seq a {FStar.Seq.Base.length s > 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Seq.Sorted.sorted_pred f s /\
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Sorted.sorted_pred f (FStar.Seq.Properties.tail s) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sorted_pred_tail’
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
       (HasType @x2 (Tm_refine_9d66f4024b4d68a20c027440b979f12e @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Seq.Sorted.fst(27,18-27,38); use=FStar.Seq.Sorted.fst(28,30-28,32)
          (Valid
           ;; def=FStar.Seq.Sorted.fst(27,18-27,38); use=FStar.Seq.Sorted.fst(28,30-28,32)
           (FStar.Seq.Sorted.sorted_pred @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(28,30-28,32)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Seq.Sorted.fst(27,49-27,76); use=FStar.Seq.Sorted.fst(28,30-28,32)
              (or
               label_2
               ;; def=FStar.Seq.Sorted.fst(27,49-27,76); use=FStar.Seq.Sorted.fst(28,30-28,32)
               (Valid
                ;; def=FStar.Seq.Sorted.fst(27,49-27,76); use=FStar.Seq.Sorted.fst(28,30-28,32)
                (FStar.Seq.Sorted.sorted_pred @x0 @x1 (FStar.Seq.Properties.tail U_zero @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(28,30-28,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(28,30-28,32)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(28,30-28,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(28,30-28,32)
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

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_tail, 1)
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
(declare-fun FStar.Seq.Sorted.sorted_pred_sorted_lemma (Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Seq.Sorted.sorted_pred_sorted_lemma@tok () Term)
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
(declare-fun Tm_refine_b9c56c29cc887e240d364f6c03116c76 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b9c56c29cc887e240d364f6c03116c76 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b9c56c29cc887e240d364f6c03116c76))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Sorted.fst(33,2-41,5); use=FStar.Seq.Sorted.fst(40,4-40,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b9c56c29cc887e240d364f6c03116c76)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(40,4-40,28)
      ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(40,4-40,28)
      (Valid
       ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(40,4-40,28)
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
;   FStar.Seq.Sorted.sorted_pred f s /\
;   (forall (pure_result: Prims.unit). FStar.Seq.Properties.sorted f s == true ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (FStar.Seq.Base.length s <= 1 == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(FStar.Seq.Base.length s <= 1 = true) ==>
;         (forall (b: Prims.bool).
;             FStar.Seq.Base.length s <= 1 == b ==>
;             0 < FStar.Seq.Base.length s /\
;             (forall (any_result: Prims.int).
;                 0 == any_result ==>
;                 (forall (any_result: a).
;                     FStar.Seq.Base.index s 0 == any_result ==>
;                     1 < FStar.Seq.Base.length s /\
;                     (forall (any_result: Prims.int).
;                         1 == any_result ==>
;                         (forall (any_result: a).
;                             FStar.Seq.Base.index s 1 == any_result ==>
;                             (forall (any_result: Prims.bool).
;                                 f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) ==
;                                 any_result ==>
;                                 (forall (any_result: Prims.prop).
;                                     f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) ==
;                                     any_result ==>
;                                     f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) /\
;                                     (forall (pure_result: Prims.unit).
;                                         f (FStar.Seq.Base.index s 0) (FStar.Seq.Base.index s 1) ==>
;                                         FStar.Seq.Base.length s > 0 /\
;                                         (forall (any_result: FStar.Seq.Base.seq a).
;                                             s == any_result ==>
;                                             FStar.Seq.Sorted.sorted_pred f s /\
;                                             (forall (pure_result: Prims.unit).
;                                                 FStar.Seq.Sorted.sorted_pred f
;                                                   (FStar.Seq.Properties.tail s) ==>
;                                                 FStar.Seq.Base.length s > 0 /\
;                                                 (forall (any_result: FStar.Seq.Base.seq a).
;                                                     s == any_result ==>
;                                                     (forall (any_result: FStar.Seq.Base.seq a).
;                                                         FStar.Seq.Properties.tail s == any_result ==>
;                                                         FStar.Seq.Base.length (FStar.Seq.Properties.tail
;                                                               s) <<
;                                                         FStar.Seq.Base.length s /\
;                                                         (forall (return_val:
;                                                             s:
;                                                             FStar.Seq.Base.seq a
;                                                               { FStar.Seq.Base.length s <<
;                                                                 FStar.Seq.Base.length s }).
;                                                             return_val ==
;                                                             FStar.Seq.Properties.tail s ==>
;                                                             FStar.Seq.Properties.tail s ==
;                                                             return_val ==>
;                                                             FStar.Seq.Sorted.sorted_pred f
;                                                               (FStar.Seq.Properties.tail s) /\
;                                                             (forall (pure_result: Prims.unit).
;                                                                 FStar.Seq.Properties.sorted f
;                                                                   (FStar.Seq.Properties.tail s) ==
;                                                                 true ==>
;                                                                 k pure_result))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec sorted_pred_sorted_lemma’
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
   ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(36,2-41,5)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(36,2-41,5)
       (Valid
        ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(36,2-41,5)
        (FStar.Seq.Sorted.sorted_pred
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_a3eb6ef57f7868748473eafd3c17271a_1
         x_28499ada6b76c01bb968c04683baf6df_2))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(36,2-41,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Seq.Sorted.fst(34,46-34,69); use=FStar.Seq.Sorted.fst(36,2-41,5)
           (or
            label_2
            ;; def=FStar.Seq.Sorted.fst(34,46-34,69); use=FStar.Seq.Sorted.fst(36,2-41,5)
            (=
             (FStar.Seq.Properties.sorted
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_a3eb6ef57f7868748473eafd3c17271a_1
              x_28499ada6b76c01bb968c04683baf6df_2)
             (BoxBool true))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(36,2-41,5)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(36,2-41,5)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(36,2-41,5)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(36,2-41,5)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(36,2-41,5)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Sorted.fst(36,2-41,5)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(36,2-41,5)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Sorted.fst(36,2-41,5)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(36,2-41,5)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Sorted.fst(36,2-41,5)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Sorted.fst(36,2-41,5)
         (and
          (implies
           ;; def=FStar.Seq.Sorted.fst(36,5-36,18); use=FStar.Seq.Sorted.fst(36,5-36,18)
           (=
            (Prims.op_LessThanOrEqual
             (FStar.Seq.Base.length
              U_zero
              x_9cd1733a5204f989dbb2f01d5984df93_0
              x_28499ada6b76c01bb968c04683baf6df_2)
             (BoxInt 1))
            (BoxBool true))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Sorted.fst(36,2-41,5)
           (not
            ;; def=FStar.Seq.Sorted.fst(36,5-36,18); use=FStar.Seq.Sorted.fst(36,5-36,18)
            (=
             (Prims.op_LessThanOrEqual
              (FStar.Seq.Base.length
               U_zero
               x_9cd1733a5204f989dbb2f01d5984df93_0
               x_28499ada6b76c01bb968c04683baf6df_2)
              (BoxInt 1))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Sorted.fst(36,2-41,5)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Seq.Sorted.fst(36,5-40,42); use=FStar.Seq.Sorted.fst(36,5-40,42)
               (=
                (Prims.op_LessThanOrEqual
                 (FStar.Seq.Base.length
                  U_zero
                  x_9cd1733a5204f989dbb2f01d5984df93_0
                  x_28499ada6b76c01bb968c04683baf6df_2)
                 (BoxInt 1))
                @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(36,2-41,5)
              (and
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(38,23-38,24)
               (or
                label_3
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(38,23-38,24)
                (<
                 (BoxInt_proj_0 (BoxInt 0))
                 (BoxInt_proj_0
                  (FStar.Seq.Base.length
                   U_zero
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   x_28499ada6b76c01bb968c04683baf6df_2))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.int)
                   ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(36,2-41,5)
                   (= (BoxInt 0) @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 x_9cd1733a5204f989dbb2f01d5984df93_0)
                      ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(36,2-41,5)
                      (=
                       (FStar.Seq.Base.index
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_28499ada6b76c01bb968c04683baf6df_2
                        (BoxInt 0))
                       @x4))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(36,2-41,5)
                     (and
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(38,35-38,36)
                      (or
                       label_4
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Sorted.fst(38,35-38,36)
                       (<
                        (BoxInt_proj_0 (BoxInt 1))
                        (BoxInt_proj_0
                         (FStar.Seq.Base.length
                          U_zero
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_28499ada6b76c01bb968c04683baf6df_2))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.int)
                          ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Sorted.fst(36,2-41,5)
                          (= (BoxInt 1) @x5))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 x_9cd1733a5204f989dbb2f01d5984df93_0)
                             ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(36,2-41,5)
                             (=
                              (FStar.Seq.Base.index
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_28499ada6b76c01bb968c04683baf6df_2
                               (BoxInt 1))
                              @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=Prims.fst(165,9-165,10); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                (=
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
                                   (BoxInt 1)))
                                 @x7))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.prop)
                                   ;; def=Prims.fst(620,13-620,14); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                   (=
                                    (Prims.b2t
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
                                       (BoxInt 1))))
                                    @x8))
                                  ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(38,4-38,10)
                                  (and
                                   ;; def=FStar.Seq.Sorted.fst(38,11-38,38); use=FStar.Seq.Sorted.fst(38,4-38,10)
                                   (or
                                    label_5
                                    ;; def=FStar.Seq.Sorted.fst(38,11-38,38); use=FStar.Seq.Sorted.fst(38,4-38,10)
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
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(38,4-38,10)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Prims.unit)
                                       ;; def=FStar.Seq.Sorted.fst(38,11-38,38); use=FStar.Seq.Sorted.fst(38,4-38,10)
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
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                      (and
                                       ;; def=FStar.Seq.Sorted.fst(26,10-26,22); use=FStar.Seq.Sorted.fst(39,26-39,27)
                                       (or
                                        label_6
                                        ;; def=FStar.Seq.Sorted.fst(26,10-26,22); use=FStar.Seq.Sorted.fst(39,26-39,27)
                                        (>
                                         (BoxInt_proj_0
                                          (FStar.Seq.Base.length
                                           U_zero
                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                           x_28499ada6b76c01bb968c04683baf6df_2))
                                         (BoxInt_proj_0 (BoxInt 0))))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                       (forall ((@x10 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x10
                                            (FStar.Seq.Base.seq
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0))
                                           ;; def=FStar.Seq.Sorted.fst(26,2-35,39); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                           (= x_28499ada6b76c01bb968c04683baf6df_2 @x10))
                                          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(39,4-39,20)
                                          (and
                                           ;; def=FStar.Seq.Sorted.fst(27,18-27,38); use=FStar.Seq.Sorted.fst(39,4-39,20)
                                           (or
                                            label_7
                                            ;; def=FStar.Seq.Sorted.fst(27,18-27,38); use=FStar.Seq.Sorted.fst(39,4-39,20)
                                            (Valid
                                             ;; def=FStar.Seq.Sorted.fst(27,18-27,38); use=FStar.Seq.Sorted.fst(39,4-39,20)
                                             (FStar.Seq.Sorted.sorted_pred
                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                              x_a3eb6ef57f7868748473eafd3c17271a_1
                                              x_28499ada6b76c01bb968c04683baf6df_2)))
                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(39,4-39,20)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (and
                                               (HasType @x11 Prims.unit)
                                               ;; def=FStar.Seq.Sorted.fst(27,49-27,76); use=FStar.Seq.Sorted.fst(39,4-39,20)
                                               (Valid
                                                ;; def=FStar.Seq.Sorted.fst(27,49-27,76); use=FStar.Seq.Sorted.fst(39,4-39,20)
                                                (FStar.Seq.Sorted.sorted_pred
                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                 x_a3eb6ef57f7868748473eafd3c17271a_1
                                                 (FStar.Seq.Properties.tail
                                                  U_zero
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                  x_28499ada6b76c01bb968c04683baf6df_2))))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                              (and
                                               ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(40,40-40,41)
                                               (or
                                                label_8
                                                ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Seq.Sorted.fst(40,40-40,41)
                                                (>
                                                 (BoxInt_proj_0
                                                  (FStar.Seq.Base.length
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                   x_28499ada6b76c01bb968c04683baf6df_2))
                                                 (BoxInt_proj_0 (BoxInt 0))))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x12
                                                    (FStar.Seq.Base.seq
                                                     U_zero
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                   ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                                   (= x_28499ada6b76c01bb968c04683baf6df_2 @x12))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                                  (forall ((@x13 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x13
                                                       (FStar.Seq.Base.seq
                                                        U_zero
                                                        x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                      ;; def=FStar.Seq.Sorted.fst(33,2-41,5); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                                      (=
                                                       (FStar.Seq.Properties.tail
                                                        U_zero
                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                        x_28499ada6b76c01bb968c04683baf6df_2)
                                                       @x13))
                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                                     (and
                                                      ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(40,34-40,42)
                                                      (or
                                                       label_9
                                                       ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(40,34-40,42)
                                                       (Valid
                                                        ;; def=FStar.Seq.Sorted.fst(36,2-41,5); use=FStar.Seq.Sorted.fst(40,34-40,42)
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
                                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                                      (forall ((@x14 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x14
                                                           Tm_refine_b9c56c29cc887e240d364f6c03116c76)
                                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                                          (=
                                                           @x14
                                                           (FStar.Seq.Properties.tail
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            x_28499ada6b76c01bb968c04683baf6df_2))
                                                          ;; def=FStar.Seq.Sorted.fst(33,2-40,42); use=FStar.Seq.Sorted.fst(36,2-41,5)
                                                          (=
                                                           (FStar.Seq.Properties.tail
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            x_28499ada6b76c01bb968c04683baf6df_2)
                                                           @x14))
                                                         ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Sorted.fst(40,4-40,28)
                                                         (and
                                                          ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(40,4-40,28)
                                                          (or
                                                           label_10
                                                           ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(40,4-40,28)
                                                           (Valid
                                                            ;; def=FStar.Seq.Sorted.fst(34,18-34,35); use=FStar.Seq.Sorted.fst(40,4-40,28)
                                                            (FStar.Seq.Sorted.sorted_pred
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             x_a3eb6ef57f7868748473eafd3c17271a_1
                                                             (FStar.Seq.Properties.tail
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              x_28499ada6b76c01bb968c04683baf6df_2))))
                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Sorted.fst(40,4-40,28)
                                                          (forall ((@x15 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x15 Prims.unit)
                                                              ;; def=FStar.Seq.Sorted.fst(34,46-34,69); use=FStar.Seq.Sorted.fst(40,4-40,28)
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
                                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(40,4-40,28)
                                                             (Valid
                                                              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Sorted.fst(40,4-40,28)
                                                              (ApplyTT @x1 @x15)))
                                                            :qid @query.18))))
                                                        :qid @query.17))))
                                                    :qid @query.16)))
                                                 :qid @query.15))))
                                             :qid @query.14))))
                                         :qid @query.13))))
                                     :qid @query.12))))
                                 :qid @query.11)))
                              :qid @query.10)))
                           :qid @query.9)))
                        :qid @query.8))))
                    :qid @query.7)))
                 :qid @query.6))))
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

; QUERY ID: (FStar.Seq.Sorted.sorted_pred_sorted_lemma, 1)
; STATUS: unsat
