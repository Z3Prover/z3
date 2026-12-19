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

(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
; Constructor
(declare-fun FStar.WellFounded.AccIntro (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@0 (Term) Universe)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@a (Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@access_smaller (Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@r (Term) Term)
; Projector
(declare-fun FStar.WellFounded.AccIntro_@x (Term) Term)
; Constructor
(declare-fun FStar.WellFounded.acc (Universe Term Term Term) Term)
; token
(declare-fun FStar.WellFounded.acc@tok (Universe) Term)
(declare-fun FStar.WellFounded.binrel (Universe Term) Term)
(declare-fun FStar.WellFounded.is_well_founded (Universe Term Term) Term)
(declare-fun FStar.WellFounded.well_founded (Universe Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_28037b762c4d6ee826b59de65aa44d47 (Term Universe Term) Term)
; x: a -> acc r x
(declare-fun Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 (Term Universe Term) Term)
; y: a -> _: squash (r y x) -> acc r y
(declare-fun Tm_arrow_a9e85a3918e66f51367761b28deb0e14 (Term Term Term Universe) Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.WellFounded.AccIntro ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 117)
  (=
   __@x0
   (FStar.WellFounded.AccIntro
    (FStar.WellFounded.AccIntro_@0 __@x0)
    (FStar.WellFounded.AccIntro_@a __@x0)
    (FStar.WellFounded.AccIntro_@r __@x0)
    (FStar.WellFounded.AccIntro_@x __@x0)
    (FStar.WellFounded.AccIntro_@access_smaller __@x0)))))
; interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,19-44,64); use=FStar.WellFounded.fst(44,52-44,64)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x1 @u2 @x3))
     (and
      ;; def=FStar.WellFounded.fst(44,19-44,64); use=FStar.WellFounded.fst(44,52-44,64)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (FStar.WellFounded.acc @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x1 @u2 @x3)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
  :named FStar.WellFounded_interpretation_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
; interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 (Prims.squash (ApplyTT (ApplyTT @x2 @x5) @x3))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (FStar.WellFounded.acc @u4 @x1 @x2 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x1 @x2 @x3 @u4)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
  :named FStar.WellFounded_interpretation_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.WellFounded_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; Constructor distinct
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 117 (Term_constr_id (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.WellFounded.AccIntro))
  :named constructor_distinct_FStar.WellFounded.AccIntro))
; Constructor distinct
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 108 (Term_constr_id (FStar.WellFounded.acc @u0 @x1 @x2 @x3)))
    :pattern ((FStar.WellFounded.acc @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.WellFounded.acc))
  :named constructor_distinct_FStar.WellFounded.acc))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.acc @u1 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (FStar.WellFounded.binrel @u1 @x6))
      (HasTypeFuel @u0 @x8 @x6)
      (HasTypeFuel @u0 @x5 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x6 @x7 @x8 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x6 @x7 @x8)))
    :qid data_elim_FStar.WellFounded.AccIntro))
  :named data_elim_FStar.WellFounded.AccIntro))
; data constructor typing intro
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.WellFounded.binrel @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x2 @x3 @x4 @u1)))
     (HasTypeFuel
      @u0
      (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.acc @u1 @x2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x2 @x3 @x4)))
    :qid data_typing_intro_FStar.WellFounded.AccIntro@tok))
  :named data_typing_intro_FStar.WellFounded.AccIntro@tok))
; Equation for FStar.WellFounded.is_well_founded
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(64,4-64,19); use=FStar.WellFounded.fst(64,4-64,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.is_well_founded @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u0 @x2)))
    :pattern ((FStar.WellFounded.is_well_founded @u0 @x1 @x2))
    :qid defn_equation_FStar.WellFounded.is_well_founded))
  :named defn_equation_FStar.WellFounded.is_well_founded))
; Equation for FStar.WellFounded.binrel
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,4-27,10); use=FStar.WellFounded.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.WellFounded.binrel @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.WellFounded.binrel @u0 @x1))
    :qid equation_FStar.WellFounded.binrel))
  :named equation_FStar.WellFounded.binrel))
; Equation for FStar.WellFounded.is_well_founded
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(64,4-64,19); use=FStar.WellFounded.fst(64,4-64,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.WellFounded.is_well_founded @u0 @x1 @x2))
     ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
        (Valid
         ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
         (FStar.Nonempty.nonempty @u0 (FStar.WellFounded.acc @u0 @x1 @x2 @x3))))
       :qid equation_FStar.WellFounded.is_well_founded.1)))
    :pattern ((FStar.WellFounded.is_well_founded @u0 @x1 @x2))
    :qid equation_FStar.WellFounded.is_well_founded))
  :named equation_FStar.WellFounded.is_well_founded))
; Equation for FStar.WellFounded.well_founded
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,4-44,16); use=FStar.WellFounded.fst(44,4-44,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.well_founded @u0 @x1 @x2)
     (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x1 @u0 @x2))
    :pattern ((FStar.WellFounded.well_founded @u0 @x1 @x2))
    :qid equation_FStar.WellFounded.well_founded))
  :named equation_FStar.WellFounded.well_founded))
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
; fresh token
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! (forall ((@u0 Universe))
   (! (= 109 (Term_constr_id (FStar.WellFounded.acc@tok @u0)))
    :pattern ((FStar.WellFounded.acc@tok @u0))
    :qid fresh_token_FStar.WellFounded.acc@tok))
  :named fresh_token_FStar.WellFounded.acc@tok))
; inversion axiom
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.WellFounded.acc @u2 @x3 @x4 @x5))
     (and
      (is-FStar.WellFounded.AccIntro @x1)
      (= @u2 (FStar.WellFounded.AccIntro_@0 @x1))
      (= @x3 (FStar.WellFounded.AccIntro_@a @x1))
      (= @x4 (FStar.WellFounded.AccIntro_@r @x1))
      (= @x5 (FStar.WellFounded.AccIntro_@x @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.WellFounded.acc @u2 @x3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.WellFounded.acc))
  :named fuel_guarded_inversion_FStar.WellFounded.acc))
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
; interpretation_Tm_abs_28037b762c4d6ee826b59de65aa44d47
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u2 @x3) @x0)
     (FStar.Nonempty.nonempty @u2 (FStar.WellFounded.acc @u2 @x1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
  :named interpretation_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! (and
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.WellFounded.acc@tok @u0))
     :pattern ((FStar.WellFounded.acc@tok @u0))
     :qid kinding_FStar.WellFounded.acc@tok))
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.WellFounded.acc@tok @u0) @x1))
     :qid kinding_FStar.WellFounded.acc@tok.1))
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2))
     :qid kinding_FStar.WellFounded.acc@tok.2))
   ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x1 (Tm_type @u0))
       (HasType @x2 (FStar.WellFounded.binrel @u0 @x1))
       (HasType @x3 @x1))
      (HasType (FStar.WellFounded.acc @u0 @x1 @x2 @x3) (Tm_type @u0)))
     :pattern ((FStar.WellFounded.acc @u0 @x1 @x2 @x3))
     :qid kinding_FStar.WellFounded.acc@tok.3)))
  :named kinding_FStar.WellFounded.acc@tok))
; kinding_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,19-44,64); use=FStar.WellFounded.fst(44,52-44,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
  :named kinding_Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2))
; kinding_Tm_arrow_a9e85a3918e66f51367761b28deb0e14
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(38,33-38,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
  :named kinding_Tm_arrow_a9e85a3918e66f51367761b28deb0e14))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,12-27,36); use=FStar.WellFounded.fst(27,22-27,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u0 @x2)))
     ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
        (Valid
         ;; def=FStar.WellFounded.fst(65,16-65,36); use=FStar.WellFounded.fst(65,16-65,36)
         (FStar.Nonempty.nonempty @u0 (FStar.WellFounded.acc @u0 @x1 @x2 @x3))))
       :qid l_quant_interp_dad73d6b1fb9f97d0f86e32e26ac67e8.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x1 @u0 @x2))))
    :qid l_quant_interp_dad73d6b1fb9f97d0f86e32e26ac67e8))
  :named l_quant_interp_dad73d6b1fb9f97d0f86e32e26ac67e8))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@0 (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@0))
  :named projection_inverse_FStar.WellFounded.AccIntro_@0))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@a (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@a))
  :named projection_inverse_FStar.WellFounded.AccIntro_@a))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.WellFounded.AccIntro_@access_smaller (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@access_smaller))
  :named projection_inverse_FStar.WellFounded.AccIntro_@access_smaller))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@r (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@r))
  :named projection_inverse_FStar.WellFounded.AccIntro_@r))
; Projection inverse
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.WellFounded.AccIntro_@x (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.WellFounded.AccIntro_@x))
  :named projection_inverse_FStar.WellFounded.AccIntro_@x))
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
; subterm ordering
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.acc @u1 @x6 @x7 @x8))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x6 @x7 @x8)))
    :qid subterm_ordering_FStar.WellFounded.AccIntro))
  :named subterm_ordering_FStar.WellFounded.AccIntro))
; name-token correspondence
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2) @x3)
     (FStar.WellFounded.acc @u0 @x1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.acc@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.WellFounded.acc @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.WellFounded.acc@tok))
  :named token_correspondence_FStar.WellFounded.acc@tok))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(18,4-18,12); use=FStar.Nonempty.fsti(18,4-18,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Nonempty.nonempty @u0 @x1) Prims.prop))
    :pattern ((FStar.Nonempty.nonempty @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty))
  :named typing_FStar.Nonempty.nonempty))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,4-27,10); use=FStar.WellFounded.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.WellFounded.binrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.WellFounded.binrel @u0 @x1))
    :qid typing_FStar.WellFounded.binrel))
  :named typing_FStar.WellFounded.binrel))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(64,4-64,19); use=FStar.WellFounded.fst(64,4-64,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.WellFounded.binrel @u0 @x1)))
     (HasType (FStar.WellFounded.is_well_founded @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.WellFounded.is_well_founded @u0 @x1 @x2))
    :qid typing_FStar.WellFounded.is_well_founded))
  :named typing_FStar.WellFounded.is_well_founded))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(44,4-44,16); use=FStar.WellFounded.fst(44,4-44,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.WellFounded.binrel @u0 @x1)))
     (HasType (FStar.WellFounded.well_founded @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.WellFounded.well_founded @u0 @x1 @x2))
    :qid typing_FStar.WellFounded.well_founded))
  :named typing_FStar.WellFounded.well_founded))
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
; typing_Tm_abs_28037b762c4d6ee826b59de65aa44d47
;;; Fact-ids: Name FStar.WellFounded.is_well_founded; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(65,2-65,36); use=FStar.WellFounded.fst(65,2-65,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_28037b762c4d6ee826b59de65aa44d47 @x0 @u1 @x2))
    :qid typing_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
  :named typing_Tm_abs_28037b762c4d6ee826b59de65aa44d47))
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
; well-founded ordering on codomain
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
    (forall ((@x9 Term) (@x10 Term))
     (! (implies
       (and
        (HasTypeFuel
         @u0
         (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
         (FStar.WellFounded.acc @u1 @x2 @x3 @x4))
        (HasType @x9 @x2)
        (HasType @x10 (Prims.squash (ApplyTT (ApplyTT @x3 @x9) @x4))))
       (Valid
        (Prims.precedes
         U_zero
         U_zero
         Prims.lex_t
         Prims.lex_t
         (ApplyTT (ApplyTT @x5 @x9) @x10)
         (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5))))
      :pattern
       ((Valid
         (Prims.precedes
          U_zero
          U_zero
          Prims.lex_t
          Prims.lex_t
          (ApplyTT (ApplyTT @x5 @x9) @x10)
          (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5))))
      :qid well_founded_ordering_on_codomain_FStar.WellFounded.AccIntro.1))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.WellFounded.AccIntro @u1 @x2 @x3 @x4 @x5)
       (FStar.WellFounded.acc @u1 @x6 @x7 @x8)))
    :qid well_founded_ordering_on_codomain_FStar.WellFounded.AccIntro))
  :named well_founded_ordering_on_codomain_FStar.WellFounded.AccIntro))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7b6d9729550f6a127e25661cf5dd7614 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(74,4-76,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
  :named refinement_kinding_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(74,4-76,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(74,4-76,7)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.WellFounded.fst(74,28-74,48); use=FStar.WellFounded.fst(74,4-76,7)
         (Valid
          ;; def=FStar.WellFounded.fst(74,28-74,48); use=FStar.WellFounded.fst(74,4-76,7)
          (FStar.Nonempty.nonempty @u2 (FStar.WellFounded.acc @u2 @x3 @x4 @x5))))
        :qid refinement_interpretation_Tm_refine_7b6d9729550f6a127e25661cf5dd7614.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
  :named refinement_interpretation_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
; haseq for Tm_refine_7b6d9729550f6a127e25661cf5dd7614
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(74,4-76,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2))))
    :qid haseqTm_refine_7b6d9729550f6a127e25661cf5dd7614))
  :named haseqTm_refine_7b6d9729550f6a127e25661cf5dd7614))

; Encoding query formula : forall (a: Type) (rel: FStar.WellFounded.binrel a) (f: FStar.WellFounded.well_founded rel).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (forall (x: a). FStar.Nonempty.nonempty (FStar.WellFounded.acc rel x)))
;     (any_result:
;     Prims.squash (forall (x: a). FStar.Nonempty.nonempty (FStar.WellFounded.acc rel x))).
;     FStar.WellFounded.is_well_founded rel
; Context: While encoding a query
; While typechecking the top-level declaration ‘let as_well_founded’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.WellFounded.binrel a @x0))
       (HasType @x2 (FStar.WellFounded.well_founded a @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.fst(74,4-76,7)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 a @x0 @x1))
         ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(74,4-76,7)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 a @x0 @x1))
            ;; def=FStar.WellFounded.fst(67,50-67,69); use=FStar.WellFounded.fst(76,4-76,7)
            (or
             label_1
             ;; def=FStar.WellFounded.fst(67,50-67,69); use=FStar.WellFounded.fst(76,4-76,7)
             (Valid
              ;; def=FStar.WellFounded.fst(67,50-67,69); use=FStar.WellFounded.fst(76,4-76,7)
              (FStar.WellFounded.is_well_founded a @x0 @x1))))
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

; QUERY ID: (FStar.WellFounded.as_well_founded, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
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
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
(push) ;; push{1
; universe local constant
(declare-fun uu___363 () Universe)
(declare-fun label_1 () Bool)
; x: a -> y: a -> _: squash (sub_r x y) -> squash (r x y)
(declare-fun Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 (Term Term Term Universe) Term)
; kinding_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
  :named kinding_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x2 @x3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x2 @x3 @x4 @u5)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
  :named FStar.WellFounded_pre_typing_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
; interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 @x1)
          (HasType @x7 (Prims.squash (ApplyTT (ApplyTT @x2 @x5) @x6))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Prims.squash (ApplyTT (ApplyTT @x3 @x5) @x6))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000.2))
      ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x1 @x2 @x3 @u4)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
  :named FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
(declare-fun Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(87,23-91,54); use=FStar.WellFounded.fst(87,23-91,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216))
  :named refinement_kinding_Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(87,23-91,54); use=FStar.WellFounded.fst(87,23-91,54)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.WellFounded.acc @u2 @x3 @x4 @x5))
      ;; def=FStar.WellFounded.fst(88,6-91,54); use=FStar.WellFounded.fst(88,6-91,54)
      ;; def=FStar.WellFounded.fst(88,6-91,54); use=FStar.WellFounded.fst(88,6-91,54)
      (Valid
       ;; def=FStar.WellFounded.fst(88,6-91,54); use=FStar.WellFounded.fst(88,6-91,54)
       (Prims.precedes
        @u2
        @u2
        (FStar.WellFounded.acc @u2 @x3 @x4 @x5)
        (FStar.WellFounded.acc @u2 @x3 @x4 @x6)
        @x1
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216))
  :named refinement_interpretation_Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216))
; haseq for Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(87,23-91,54); use=FStar.WellFounded.fst(87,23-91,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (FStar.WellFounded.acc @u0 @x1 @x2 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_be8bc8b2ed7d4e3de3b21eaede787216))
  :named haseqTm_refine_be8bc8b2ed7d4e3de3b21eaede787216))
; x: a -> acc_r: acc r x {acc_r << acc_r} -> Tot (acc sub_r x)
(declare-fun Tm_arrow_9e880b29e736437aa5fd3d3387a84141 (Term Universe Term Term Term Term) Term)
; kinding_Tm_arrow_9e880b29e736437aa5fd3d3387a84141
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-91,54); use=FStar.WellFounded.fst(87,19-91,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_arrow_9e880b29e736437aa5fd3d3387a84141 @x0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_9e880b29e736437aa5fd3d3387a84141 @x0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1)))
    :qid kinding_Tm_arrow_9e880b29e736437aa5fd3d3387a84141))
  :named kinding_Tm_arrow_9e880b29e736437aa5fd3d3387a84141))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-91,54); use=FStar.WellFounded.fst(87,19-91,54)
  (forall
    ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_9e880b29e736437aa5fd3d3387a84141 @x2 @u3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_9e880b29e736437aa5fd3d3387a84141 @x2 @u3 @x4 @x5 @x6 @x7)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_9e880b29e736437aa5fd3d3387a84141))
  :named FStar.WellFounded_pre_typing_Tm_arrow_9e880b29e736437aa5fd3d3387a84141))
; interpretation_Tm_arrow_9e880b29e736437aa5fd3d3387a84141
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-91,54); use=FStar.WellFounded.fst(87,19-91,54)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9e880b29e736437aa5fd3d3387a84141 @x1 @u2 @x3 @x4 @x5 @x6))
     (and
      ;; def=FStar.WellFounded.fst(83,21-91,54); use=FStar.WellFounded.fst(87,19-91,54)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x7 @x1)
          (HasType @x8 (Tm_refine_be8bc8b2ed7d4e3de3b21eaede787216 @u2 @x1 @x3 @x7 @x4 @x5)))
         (HasType (ApplyTT (ApplyTT @x0 @x7) @x8) (FStar.WellFounded.acc @u2 @x1 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.WellFounded_interpretation_Tm_arrow_9e880b29e736437aa5fd3d3387a84141.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(83,21-91,54); use=FStar.WellFounded.fst(87,19-91,54)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.WellFounded_interpretation_Tm_arrow_9e880b29e736437aa5fd3d3387a84141.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9e880b29e736437aa5fd3d3387a84141 @x1 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_9e880b29e736437aa5fd3d3387a84141))
  :named FStar.WellFounded_interpretation_Tm_arrow_9e880b29e736437aa5fd3d3387a84141))

; Encoding query formula : forall (a: Type)
;   (r: FStar.WellFounded.binrel a)
;   (sub_r: FStar.WellFounded.binrel a)
;   (sub_w: (x: a -> y: a -> _: Prims.squash (sub_r x y) -> Prims.squash (r x y)))
;   (r_wf: FStar.WellFounded.well_founded r)
;   (x: a)
;   (acc_r: FStar.WellFounded.acc r x)
;   (aux:
;   (x: a -> acc_r: FStar.WellFounded.acc r x {acc_r << acc_r}
;       -> Prims.Tot (FStar.WellFounded.acc sub_r x))).
;   (* - Could not prove post-condition *)
;   forall (y: a) (sub_r_y_x: Prims.squash (sub_r y x)).
;     (* - Could not prove post-condition *)
;     forall (any_result: Prims.bool)
;       (b: (y: a -> _: Prims.squash (r y x) -> FStar.WellFounded.acc r y)).
;       acc_r == FStar.WellFounded.AccIntro b ==> b y (sub_w y x sub_r_y_x) << acc_r
; Context: While encoding a query
; While typechecking the top-level declaration ‘let subrelation_wf’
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
       (HasType @x0 (Tm_type uu___363))
       (HasType @x1 (FStar.WellFounded.binrel uu___363 @x0))
       (HasType @x2 (FStar.WellFounded.binrel uu___363 @x0))
       (HasType @x3 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x0 @x2 @x1 uu___363))
       (HasType @x4 (FStar.WellFounded.well_founded uu___363 @x0 @x1))
       (HasType @x5 @x0)
       (HasType @x6 (FStar.WellFounded.acc uu___363 @x0 @x1 @x5))
       (HasType @x7 (Tm_arrow_9e880b29e736437aa5fd3d3387a84141 @x0 uu___363 @x1 @x5 @x6 @x2)))
      ;; def=FStar.WellFounded.fst(88,6-91,54); use=FStar.WellFounded.fst(88,6-91,54)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and (HasType @x8 @x0) (HasType @x9 (Prims.squash (ApplyTT (ApplyTT @x2 @x8) @x5))))
         ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(89,8-91,53)
         (forall ((@x10 Term))
          (! (implies
            (HasType @x10 Prims.bool)
            ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.fst(89,8-91,53)
            (forall ((@x11 Term))
             (! (implies
               (and
                (HasType @x11 (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x0 @x1 @x5 uu___363))
                ;; def=FStar.WellFounded.fst(87,23-91,23); use=FStar.WellFounded.fst(90,17-91,23)
                (= @x6 (FStar.WellFounded.AccIntro uu___363 @x0 @x1 @x5 @x11)))
               ;; def=FStar.WellFounded.fst(88,6-91,54); use=FStar.WellFounded.fst(91,27-91,52)
               (or
                label_1
                ;; def=FStar.WellFounded.fst(88,6-91,54); use=FStar.WellFounded.fst(91,27-91,52)
                (Valid
                 ;; def=FStar.WellFounded.fst(88,6-91,54); use=FStar.WellFounded.fst(91,27-91,52)
                 (Prims.precedes
                  uu___363
                  uu___363
                  (FStar.WellFounded.acc uu___363 @x0 @x1 @x8)
                  (FStar.WellFounded.acc uu___363 @x0 @x1 @x5)
                  (ApplyTT (ApplyTT @x11 @x8) (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x5) @x9))
                  @x6))))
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

; QUERY ID: (FStar.WellFounded.subrelation_wf, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.WellFounded.__proj__AccIntro__item__access_smaller
 (Universe Term Term Term Term)
 Term)
(declare-fun FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok (Universe) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; projectee: acc r x -> Prims.GTot (y: a -> _: squash (r y x) -> acc r y)
(declare-fun Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe (Universe) Term)
; x: a -> y: a -> _: squash (sub_r x y) -> squash (r x y)
(declare-fun Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 (Term Term Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.WellFounded.fix_F; Namespace FStar.WellFounded
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0) @x1) @x2)
       @x3)
      @x4))
    :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_d03fc3f74b13b996819c1bbccc3bb58e))
  :named @kick_partial_app_d03fc3f74b13b996819c1bbccc3bb58e))
; interpretation_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe
;;; Fact-ids: Name FStar.WellFounded.__proj__AccIntro__item__access_smaller; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(37,11-38,63)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe @u1))
     (and
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(37,11-38,63)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.WellFounded.binrel @u1 @x2))
          (HasType @x4 @x2)
          (HasType @x5 (FStar.WellFounded.acc @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x2 @x3 @x4 @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(37,11-38,63)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.WellFounded_interpretation_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe.2))
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(37,11-38,63)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.WellFounded.binrel @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.WellFounded_interpretation_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe.3))
      ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(37,11-38,63)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.WellFounded.binrel @u1 @x2))
          (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe @u1)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe))
  :named FStar.WellFounded_interpretation_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe))
; interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000
;;; Fact-ids: Name FStar.WellFounded.subrelation_wf; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType @x6 @x1)
          (HasType @x7 (Prims.squash (ApplyTT (ApplyTT @x2 @x5) @x6))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Prims.squash (ApplyTT (ApplyTT @x3 @x5) @x6))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000.2))
      ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x1 @x2 @x3 @u4)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
  :named FStar.WellFounded_interpretation_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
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
;;; Fact-ids: Name FStar.WellFounded.__proj__AccIntro__item__access_smaller; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.WellFounded.fst(38,15-38,29)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0)
     (Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe @u0))
    :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0))
    :qid function_token_typing_FStar.WellFounded.__proj__AccIntro__item__access_smaller))
  :named function_token_typing_FStar.WellFounded.__proj__AccIntro__item__access_smaller))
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
; kinding_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe
;;; Fact-ids: Name FStar.WellFounded.__proj__AccIntro__item__access_smaller; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(37,11-38,63)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe))
  :named kinding_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe))
; kinding_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000
;;; Fact-ids: Name FStar.WellFounded.subrelation_wf; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(83,21-84,42); use=FStar.WellFounded.fst(84,12-84,42)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
  :named kinding_Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Projector equation
;;; Fact-ids: Name FStar.WellFounded.__proj__AccIntro__item__access_smaller; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.WellFounded.fst(38,15-38,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4)
     (FStar.WellFounded.AccIntro_@access_smaller @x4))
    :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4))
    :qid proj_equation_FStar.WellFounded.AccIntro_@access_smaller))
  :named proj_equation_FStar.WellFounded.AccIntro_@access_smaller))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.WellFounded.__proj__AccIntro__item__access_smaller; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.WellFounded.fst(38,15-38,29)
  (forall ((@u0 Universe))
   (! ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.WellFounded.fst(38,15-38,29)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0) @x1)
          @x2)
         @x3)
        @x4)
       (FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0) @x1)
           @x2)
          @x3)
         @x4))
      :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.WellFounded.__proj__AccIntro__item__access_smaller.1))
    :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0))
    :qid token_correspondence_FStar.WellFounded.__proj__AccIntro__item__access_smaller))
  :named token_correspondence_FStar.WellFounded.__proj__AccIntro__item__access_smaller))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.__proj__AccIntro__item__access_smaller; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,15-38,29); use=FStar.WellFounded.fst(38,15-38,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.WellFounded.binrel @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (FStar.WellFounded.acc @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4)
      (Tm_arrow_a9e85a3918e66f51367761b28deb0e14 @x1 @x2 @x3 @u0)))
    :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.WellFounded.__proj__AccIntro__item__access_smaller))
  :named typing_FStar.WellFounded.__proj__AccIntro__item__access_smaller))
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
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun
 Tm_refine_c6670eba3d67d90dd755e7f2524aeced
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(102,49-107,50); use=FStar.WellFounded.fst(102,49-107,50)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_c6670eba3d67d90dd755e7f2524aeced @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_c6670eba3d67d90dd755e7f2524aeced @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c6670eba3d67d90dd755e7f2524aeced))
  :named refinement_kinding_Tm_refine_c6670eba3d67d90dd755e7f2524aeced))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(102,49-107,50); use=FStar.WellFounded.fst(102,49-107,50)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_c6670eba3d67d90dd755e7f2524aeced @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 (Prims.squash (ApplyTT (ApplyTT @x9 @x10) @x5)))
      ;; def=FStar.WellFounded.fst(105,10-107,50); use=FStar.WellFounded.fst(105,10-107,50)
      ;; def=FStar.WellFounded.fst(105,10-107,50); use=FStar.WellFounded.fst(105,10-107,50)
      (Valid
       ;; def=FStar.WellFounded.fst(105,10-107,50); use=FStar.WellFounded.fst(105,10-107,50)
       (Prims.precedes
        @u2
        @u2
        (FStar.WellFounded.acc @u2 @x3 @x4 @x5)
        (FStar.WellFounded.acc @u2 @x3 @x4 @x6)
        @x7
        @x8))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_c6670eba3d67d90dd755e7f2524aeced @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_c6670eba3d67d90dd755e7f2524aeced))
  :named refinement_interpretation_Tm_refine_c6670eba3d67d90dd755e7f2524aeced))
; haseq for Tm_refine_c6670eba3d67d90dd755e7f2524aeced
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(102,49-107,50); use=FStar.WellFounded.fst(102,49-107,50)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_c6670eba3d67d90dd755e7f2524aeced @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero (Prims.squash (ApplyTT (ApplyTT @x7 @x8) @x3)))))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_c6670eba3d67d90dd755e7f2524aeced @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_c6670eba3d67d90dd755e7f2524aeced))
  :named haseqTm_refine_c6670eba3d67d90dd755e7f2524aeced))
; x: a -> acc_r: acc r x -> y: a -> p: squash (sub_r y x) {acc_r << acc_r} -> Tot (acc sub_r y)
(declare-fun Tm_arrow_a2d1ad0052dea985061a69075e4c4192 (Term Universe Term Term Term Term) Term)
; kinding_Tm_arrow_a2d1ad0052dea985061a69075e4c4192
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(94,28-107,50); use=FStar.WellFounded.fst(102,23-107,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_arrow_a2d1ad0052dea985061a69075e4c4192 @x0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_a2d1ad0052dea985061a69075e4c4192 @x0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1)))
    :qid kinding_Tm_arrow_a2d1ad0052dea985061a69075e4c4192))
  :named kinding_Tm_arrow_a2d1ad0052dea985061a69075e4c4192))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(94,28-107,50); use=FStar.WellFounded.fst(102,23-107,50)
  (forall
    ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a2d1ad0052dea985061a69075e4c4192 @x2 @u3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_a2d1ad0052dea985061a69075e4c4192 @x2 @u3 @x4 @x5 @x6 @x7)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_a2d1ad0052dea985061a69075e4c4192))
  :named FStar.WellFounded_pre_typing_Tm_arrow_a2d1ad0052dea985061a69075e4c4192))
; interpretation_Tm_arrow_a2d1ad0052dea985061a69075e4c4192
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(94,28-107,50); use=FStar.WellFounded.fst(102,23-107,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a2d1ad0052dea985061a69075e4c4192 @x1 @u2 @x3 @x4 @x5 @x6))
     (and
      ;; def=FStar.WellFounded.fst(94,28-107,50); use=FStar.WellFounded.fst(102,23-107,50)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x7 @x1)
          (HasType @x8 (FStar.WellFounded.acc @u2 @x1 @x3 @x7))
          (HasType @x9 @x1)
          (HasType
           @x10
           (Tm_refine_c6670eba3d67d90dd755e7f2524aeced @u2 @x1 @x3 @x7 @x4 @x8 @x5 @x6 @x9)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10)
          (FStar.WellFounded.acc @u2 @x1 @x6 @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9) @x10))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a2d1ad0052dea985061a69075e4c4192.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(94,28-107,50); use=FStar.WellFounded.fst(102,23-107,50)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a2d1ad0052dea985061a69075e4c4192.2))
      ;; def=FStar.WellFounded.fst(94,28-107,50); use=FStar.WellFounded.fst(102,23-107,50)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 (FStar.WellFounded.acc @u2 @x1 @x3 @x7)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x7) @x8)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a2d1ad0052dea985061a69075e4c4192.3))
      ;; def=FStar.WellFounded.fst(94,28-107,50); use=FStar.WellFounded.fst(102,23-107,50)
      (forall ((@x7 Term) (@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x7 @x1)
          (HasType @x8 (FStar.WellFounded.acc @u2 @x1 @x3 @x7))
          (HasType @x9 @x1))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x7) @x8) @x9))
        :qid FStar.WellFounded_interpretation_Tm_arrow_a2d1ad0052dea985061a69075e4c4192.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a2d1ad0052dea985061a69075e4c4192 @x1 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_a2d1ad0052dea985061a69075e4c4192))
  :named FStar.WellFounded_interpretation_Tm_arrow_a2d1ad0052dea985061a69075e4c4192))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0) @x1) @x2)
       @x3)
      @x4))
    :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_81b8858c7005082765613c1dce609340))
  :named @kick_partial_app_81b8858c7005082765613c1dce609340))
; x: a -> squash (nonempty (acc sub_r x))
(declare-fun Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 (Term Universe Term) Term)
; kinding_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(94,28-94,29); use=FStar.WellFounded.fst(100,4-110,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2))
  :named kinding_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(94,28-94,29); use=FStar.WellFounded.fst(100,4-110,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 @x2 @u3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 @x2 @u3 @x4)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2))
  :named FStar.WellFounded_pre_typing_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2))
; interpretation_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(94,28-94,29); use=FStar.WellFounded.fst(100,4-110,5)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 @x1 @u2 @x3))
     (and
      ;; def=FStar.WellFounded.fst(94,28-94,29); use=FStar.WellFounded.fst(100,4-110,5)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType
          (ApplyTT @x0 @x4)
          (Prims.squash (FStar.Nonempty.nonempty @u2 (FStar.WellFounded.acc @u2 @x1 @x3 @x4)))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 @x1 @u2 @x3)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2))
  :named FStar.WellFounded_interpretation_Tm_arrow_7c17c833d3d5eb65740b038c0df57af2))
(declare-fun Tm_refine_7b6d9729550f6a127e25661cf5dd7614 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(100,4-110,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
  :named refinement_kinding_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(100,4-110,5)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(100,4-110,5)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x3)
         ;; def=FStar.WellFounded.fst(100,28-100,50); use=FStar.WellFounded.fst(100,4-110,5)
         (Valid
          ;; def=FStar.WellFounded.fst(100,28-100,50); use=FStar.WellFounded.fst(100,4-110,5)
          (FStar.Nonempty.nonempty @u2 (FStar.WellFounded.acc @u2 @x3 @x4 @x5))))
        :qid refinement_interpretation_Tm_refine_7b6d9729550f6a127e25661cf5dd7614.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
  :named refinement_interpretation_Tm_refine_7b6d9729550f6a127e25661cf5dd7614))
; haseq for Tm_refine_7b6d9729550f6a127e25661cf5dd7614
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(109,16-109,31); use=FStar.WellFounded.fst(100,4-110,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 @u0 @x1 @x2))))
    :qid haseqTm_refine_7b6d9729550f6a127e25661cf5dd7614))
  :named haseqTm_refine_7b6d9729550f6a127e25661cf5dd7614))

; Encoding query formula : forall (a: Type)
;   (r: FStar.WellFounded.binrel a)
;   (sub_r: FStar.WellFounded.binrel a)
;   (sub_w: (x: a -> y: a -> _: Prims.squash (sub_r x y) -> Prims.squash (r x y)))
;   (r_wf: FStar.WellFounded.well_founded r).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.WellFounded.is_well_founded sub_r ==> p pure_result) ==>
;     (forall (x: a)
;         (x: a)
;         (acc_r: FStar.WellFounded.acc r x)
;         (y: a)
;         (p: Prims.squash (sub_r y x))
;         (acc_y:
;         (
;               x: a ->
;               acc_r: FStar.WellFounded.acc r x ->
;               y: a ->
;               p: Prims.squash (sub_r y x) {acc_r << acc_r}
;             -> Prims.Tot (FStar.WellFounded.acc sub_r y))).
;         (* - Could not prove post-condition *)
;         forall (y: a) (_: Prims.squash (sub_r y y)).
;           (* - Could not prove termination of this recursive call *)
;           acc_r.access_smaller y (sub_w y x p) << acc_r) /\
;     (forall (any_result:
;         (x: a -> Prims.squash (FStar.Nonempty.nonempty (FStar.WellFounded.acc sub_r x))))
;         (any_result:
;         Prims.squash (forall (x: a). FStar.Nonempty.nonempty (FStar.WellFounded.acc sub_r x)))
;         (any_result:
;         Prims.squash (forall (x: a). FStar.Nonempty.nonempty (FStar.WellFounded.acc sub_r x))).
;         p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let subrelation_squash_wf’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.WellFounded.binrel a @x0))
       (HasType @x2 (FStar.WellFounded.binrel a @x0))
       (HasType @x3 (Tm_arrow_a8c48f6fba3fd1b87ad6d634c9b01000 @x0 @x2 @x1 a))
       (HasType @x4 (FStar.WellFounded.well_founded a @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.WellFounded.fst(100,4-110,5)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              ;; def=FStar.WellFounded.fst(99,10-99,33); use=FStar.WellFounded.fst(100,4-110,5)
              (or
               label_2
               ;; def=FStar.WellFounded.fst(99,10-99,33); use=FStar.WellFounded.fst(100,4-110,5)
               (Valid
                ;; def=FStar.WellFounded.fst(99,10-99,33); use=FStar.WellFounded.fst(100,4-110,5)
                (FStar.WellFounded.is_well_founded a @x0 @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(100,4-110,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(100,4-110,5)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(100,4-110,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(100,4-110,5)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.fst(100,4-110,5)
         (and
          ;; def=FStar.WellFounded.fst(100,4-110,5); use=FStar.WellFounded.fst(100,4-110,5)
          (forall ((@x6 Term) (@x7 Term) (@x8 Term) (@x9 Term) (@x10 Term) (@x11 Term))
           (! (implies
             (and
              (HasType @x6 @x0)
              (HasType @x7 @x0)
              (HasType @x8 (FStar.WellFounded.acc a @x0 @x1 @x7))
              (HasType @x9 @x0)
              (HasType @x10 (Prims.squash (ApplyTT (ApplyTT @x2 @x9) @x7)))
              (HasType @x11 (Tm_arrow_a2d1ad0052dea985061a69075e4c4192 @x0 a @x1 @x7 @x8 @x2)))
             ;; def=FStar.WellFounded.fst(105,19-107,50); use=FStar.WellFounded.fst(105,19-107,50)
             (forall ((@x12 Term) (@x13 Term))
              (! (implies
                (and
                 (HasType @x12 @x0)
                 (HasType @x13 (Prims.squash (ApplyTT (ApplyTT @x2 @x12) @x9))))
                ;; def=FStar.WellFounded.fst(105,10-107,50); use=FStar.WellFounded.fst(105,19-107,50)
                (or
                 label_3
                 ;; def=FStar.WellFounded.fst(105,10-107,50); use=FStar.WellFounded.fst(105,19-107,50)
                 (Valid
                  ;; def=FStar.WellFounded.fst(105,10-107,50); use=FStar.WellFounded.fst(105,19-107,50)
                  (Prims.precedes
                   a
                   a
                   (FStar.WellFounded.acc a @x0 @x1 @x9)
                   (FStar.WellFounded.acc a @x0 @x1 @x7)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok a)
                         @x0)
                        @x1)
                       @x7)
                      @x8)
                     @x9)
                    (ApplyTT (ApplyTT (ApplyTT @x3 @x9) @x7) @x10))
                   @x8))))
               :qid @query.4)))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(100,4-110,5)
          (forall ((@x6 Term))
           (! (implies
             (HasType @x6 (Tm_arrow_7c17c833d3d5eb65740b038c0df57af2 @x0 a @x2))
             ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(100,4-110,5)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 a @x0 @x2))
                ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(100,4-110,5)
                (forall ((@x8 Term))
                 (! (implies
                   (HasType @x8 (Tm_refine_7b6d9729550f6a127e25661cf5dd7614 a @x0 @x2))
                   ;; def=Prims.fst(419,90-419,102); use=FStar.WellFounded.fst(100,4-110,5)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=FStar.WellFounded.fst(100,4-110,5)
                    (ApplyTT @x5 @x8)))
                  :qid @query.7)))
               :qid @query.6)))
            :qid @query.5))))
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

; QUERY ID: (FStar.WellFounded.subrelation_squash_wf, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; x: a -> y: a -> _: squash (r x y) -> squash (r x y)
(declare-fun Tm_arrow_b4640690963df74fd511b90bc4b393df (Term Term Universe) Term)
; kinding_Tm_arrow_b4640690963df74fd511b90bc4b393df
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(97,48-112,38); use=FStar.WellFounded.fst(114,2-114,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_b4640690963df74fd511b90bc4b393df @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_b4640690963df74fd511b90bc4b393df @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_b4640690963df74fd511b90bc4b393df))
  :named kinding_Tm_arrow_b4640690963df74fd511b90bc4b393df))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(97,48-112,38); use=FStar.WellFounded.fst(114,2-114,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_b4640690963df74fd511b90bc4b393df @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_b4640690963df74fd511b90bc4b393df @x2 @x3 @u4)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_b4640690963df74fd511b90bc4b393df))
  :named FStar.WellFounded_pre_typing_Tm_arrow_b4640690963df74fd511b90bc4b393df))
; interpretation_Tm_arrow_b4640690963df74fd511b90bc4b393df
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(97,48-112,38); use=FStar.WellFounded.fst(114,2-114,55)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b4640690963df74fd511b90bc4b393df @x1 @x2 @u3))
     (and
      ;; def=FStar.WellFounded.fst(97,48-112,38); use=FStar.WellFounded.fst(114,2-114,55)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Prims.squash (ApplyTT (ApplyTT @x2 @x4) @x5))))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Prims.squash (ApplyTT (ApplyTT @x2 @x4) @x5))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_b4640690963df74fd511b90bc4b393df.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(97,48-112,38); use=FStar.WellFounded.fst(114,2-114,55)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_b4640690963df74fd511b90bc4b393df.2))
      ;; def=FStar.WellFounded.fst(97,48-112,38); use=FStar.WellFounded.fst(114,2-114,55)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_b4640690963df74fd511b90bc4b393df.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b4640690963df74fd511b90bc4b393df @x1 @x2 @u3)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_b4640690963df74fd511b90bc4b393df))
  :named FStar.WellFounded_interpretation_Tm_arrow_b4640690963df74fd511b90bc4b393df))
; Encoding query formula : forall (a: Type) (r: FStar.WellFounded.binrel a) (r_wf: FStar.WellFounded.well_founded r).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.WellFounded.is_well_founded r ==> p pure_result) ==>
;     (forall (_: a) (_: a) (_: Prims.squash (r _ _)). (* - Could not prove post-condition *) r _ _) /\
;     (forall (any_result: (x: a -> y: a -> _: Prims.squash (r x y) -> Prims.squash (r x y)))
;         (pure_result: Prims.unit).
;         FStar.WellFounded.is_well_founded r ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_well_founded_of_well_founded’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.WellFounded.binrel a @x0))
       (HasType @x2 (FStar.WellFounded.well_founded a @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.WellFounded.fst(114,2-114,55)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.WellFounded.fst(113,10-113,29); use=FStar.WellFounded.fst(114,2-114,55)
              (or
               label_2
               ;; def=FStar.WellFounded.fst(113,10-113,29); use=FStar.WellFounded.fst(114,2-114,55)
               (Valid
                ;; def=FStar.WellFounded.fst(113,10-113,29); use=FStar.WellFounded.fst(114,2-114,55)
                (FStar.WellFounded.is_well_founded a @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(114,2-114,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(114,2-114,55)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(114,2-114,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(114,2-114,55)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.fst(114,2-114,55)
         (and
          ;; def=FStar.WellFounded.fst(114,2-114,55); use=FStar.WellFounded.fst(114,2-114,55)
          (forall ((@x4 Term) (@x5 Term) (@x6 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              (HasType @x5 @x0)
              (HasType @x6 (Prims.squash (ApplyTT (ApplyTT @x1 @x4) @x5))))
             ;; def=FStar.WellFounded.fst(97,61-97,66); use=FStar.WellFounded.fst(114,47-114,49)
             (or
              label_3
              ;; def=FStar.WellFounded.fst(97,61-97,66); use=FStar.WellFounded.fst(114,47-114,49)
              (Valid
               ;; def=FStar.WellFounded.fst(97,61-97,66); use=FStar.WellFounded.fst(114,47-114,49)
               (ApplyTT (ApplyTT @x1 @x4) @x5))))
            :qid @query.3))
          ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(114,2-114,55)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_arrow_b4640690963df74fd511b90bc4b393df @x0 @x1 a))
             ;; def=Prims.fst(409,36-409,97); use=FStar.WellFounded.fst(114,2-114,23)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=FStar.WellFounded.fst(99,10-99,33); use=FStar.WellFounded.fst(114,2-114,23)
                 (Valid
                  ;; def=FStar.WellFounded.fst(99,10-99,33); use=FStar.WellFounded.fst(114,2-114,23)
                  (FStar.WellFounded.is_well_founded a @x0 @x1)))
                ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(114,2-114,23)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.fst(114,2-114,23)
                 (ApplyTT @x3 @x5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.WellFounded.is_well_founded_of_well_founded, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.WellFounded.inverse_image (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.WellFounded.inverse_image@tok (Universe Universe) Term)
(declare-fun Tm_abs_a3fa330f24fcb48e8109b06d49df7f47 (Term Universe Term Term) Term)
; _: a -> b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; r_b: binrel b -> f: (_: a -> b) -> binrel a
(declare-fun Tm_arrow_ec07ed8e1976725e8247c60695f54ae7 (Universe Universe) Term)
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,20-124,35); use=FStar.WellFounded.fst(124,68-124,74)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.WellFounded.fst(124,20-124,35); use=FStar.WellFounded.fst(124,68-124,74)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.WellFounded_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; interpretation_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,20-124,90); use=FStar.WellFounded.fst(124,22-124,90)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ec07ed8e1976725e8247c60695f54ae7 @u1 @u2))
     (and
      ;; def=FStar.WellFounded.fst(124,20-124,90); use=FStar.WellFounded.fst(124,22-124,90)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.WellFounded.binrel @u2 @x4))
          (HasType @x6 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x3 @x4 @u1 @u2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (FStar.WellFounded.binrel @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(124,20-124,90); use=FStar.WellFounded.fst(124,22-124,90)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7.2))
      ;; def=FStar.WellFounded.fst(124,20-124,90); use=FStar.WellFounded.fst(124,22-124,90)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7.3))
      ;; def=FStar.WellFounded.fst(124,20-124,90); use=FStar.WellFounded.fst(124,22-124,90)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.WellFounded.binrel @u2 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ec07ed8e1976725e8247c60695f54ae7 @u1 @u2)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7))
  :named FStar.WellFounded_interpretation_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7))
; Equation for FStar.WellFounded.inverse_image
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,4-124,17); use=FStar.WellFounded.fst(124,4-124,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_abs_a3fa330f24fcb48e8109b06d49df7f47 @x2 @u0 @x4 @x5))
    :pattern ((FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.WellFounded.inverse_image))
  :named equation_FStar.WellFounded.inverse_image))
; function token typing
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,4-124,17); use=FStar.WellFounded.fst(124,4-124,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.WellFounded.inverse_image@tok @u0 @u1)
     (Tm_arrow_ec07ed8e1976725e8247c60695f54ae7 @u0 @u1))
    :pattern ((FStar.WellFounded.inverse_image@tok @u0 @u1))
    :qid function_token_typing_FStar.WellFounded.inverse_image))
  :named function_token_typing_FStar.WellFounded.inverse_image))
; interpretation_Tm_abs_a3fa330f24fcb48e8109b06d49df7f47
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(125,13-125,28); use=FStar.WellFounded.fst(125,13-125,28)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_a3fa330f24fcb48e8109b06d49df7f47 @x2 @u3 @x4 @x5) @x0) @x1)
     (ApplyTT (ApplyTT @x4 (ApplyTT @x5 @x0)) (ApplyTT @x5 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_a3fa330f24fcb48e8109b06d49df7f47 @x2 @u3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_a3fa330f24fcb48e8109b06d49df7f47))
  :named interpretation_Tm_abs_a3fa330f24fcb48e8109b06d49df7f47))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,20-124,35); use=FStar.WellFounded.fst(124,68-124,74)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; kinding_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,20-124,90); use=FStar.WellFounded.fst(124,22-124,90)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ec07ed8e1976725e8247c60695f54ae7 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_ec07ed8e1976725e8247c60695f54ae7 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7))
  :named kinding_Tm_arrow_ec07ed8e1976725e8247c60695f54ae7))
; Name-token correspondence
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,4-124,17); use=FStar.WellFounded.fst(124,4-124,17)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.WellFounded.fst(124,4-124,17); use=FStar.WellFounded.fst(124,4-124,17)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.inverse_image@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.inverse_image@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_FStar.WellFounded.inverse_image.1))
    :pattern ((FStar.WellFounded.inverse_image@tok @u0 @u1))
    :qid token_correspondence_FStar.WellFounded.inverse_image))
  :named token_correspondence_FStar.WellFounded.inverse_image))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(124,4-124,17); use=FStar.WellFounded.fst(124,4-124,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.WellFounded.binrel @u1 @x3))
      (HasType @x5 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1)))
     (HasType
      (FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.WellFounded.binrel @u0 @x2)))
    :pattern ((FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.WellFounded.inverse_image))
  :named typing_FStar.WellFounded.inverse_image))
; typing_Tm_abs_a3fa330f24fcb48e8109b06d49df7f47
;;; Fact-ids: Name FStar.WellFounded.inverse_image; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(125,13-125,28); use=FStar.WellFounded.fst(125,13-125,28)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a3fa330f24fcb48e8109b06d49df7f47 @x0 @u1 @x2 @x3)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_a3fa330f24fcb48e8109b06d49df7f47 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a3fa330f24fcb48e8109b06d49df7f47))
  :named typing_Tm_abs_a3fa330f24fcb48e8109b06d49df7f47))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_1 () Bool)

(declare-fun
 Tm_refine_11dc41840b820d3ea81e32f0a3507b1c
 (Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(131,23-135,46); use=FStar.WellFounded.fst(131,23-135,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_11dc41840b820d3ea81e32f0a3507b1c @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_11dc41840b820d3ea81e32f0a3507b1c @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_11dc41840b820d3ea81e32f0a3507b1c))
  :named refinement_kinding_Tm_refine_11dc41840b820d3ea81e32f0a3507b1c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(131,23-135,46); use=FStar.WellFounded.fst(131,23-135,46)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_11dc41840b820d3ea81e32f0a3507b1c @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.WellFounded.acc @u2 @x3 @x4 (ApplyTT @x5 @x6)))
      ;; def=FStar.WellFounded.fst(134,6-135,46); use=FStar.WellFounded.fst(134,6-135,46)
      ;; def=FStar.WellFounded.fst(134,6-135,46); use=FStar.WellFounded.fst(134,6-135,46)
      (Valid
       ;; def=FStar.WellFounded.fst(134,6-135,46); use=FStar.WellFounded.fst(134,6-135,46)
       (Prims.precedes
        @u2
        @u2
        (FStar.WellFounded.acc @u2 @x3 @x4 (ApplyTT @x5 @x6))
        (FStar.WellFounded.acc @u2 @x3 @x4 (ApplyTT @x5 @x7))
        @x1
        @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_11dc41840b820d3ea81e32f0a3507b1c @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_11dc41840b820d3ea81e32f0a3507b1c))
  :named refinement_interpretation_Tm_refine_11dc41840b820d3ea81e32f0a3507b1c))
; haseq for Tm_refine_11dc41840b820d3ea81e32f0a3507b1c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(131,23-135,46); use=FStar.WellFounded.fst(131,23-135,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_11dc41840b820d3ea81e32f0a3507b1c @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u0 (FStar.WellFounded.acc @u0 @x1 @x2 (ApplyTT @x3 @x4)))))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_11dc41840b820d3ea81e32f0a3507b1c @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_11dc41840b820d3ea81e32f0a3507b1c))
  :named haseqTm_refine_11dc41840b820d3ea81e32f0a3507b1c))
; x: a -> acc_r_b: acc r_b (f x) {acc_r_b << acc_r_b} -> Tot (acc (inverse_image r_b f) x)
(declare-fun
 Tm_arrow_822951827b9dd3e4f469ed324bab498b
 (Term Universe Term Term Term Term Term Universe)
 Term)
; kinding_Tm_arrow_822951827b9dd3e4f469ed324bab498b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(127,23-135,46); use=FStar.WellFounded.fst(131,19-135,46)
  (forall
    ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@u7 Universe))
   (! (HasType
     (Tm_arrow_822951827b9dd3e4f469ed324bab498b @x0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
     (Tm_type (U_max @u7 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_822951827b9dd3e4f469ed324bab498b @x0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
       (Tm_type (U_max @u7 @u1))))
    :qid kinding_Tm_arrow_822951827b9dd3e4f469ed324bab498b))
  :named kinding_Tm_arrow_822951827b9dd3e4f469ed324bab498b))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(127,23-135,46); use=FStar.WellFounded.fst(131,19-135,46)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@u9 Universe))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_822951827b9dd3e4f469ed324bab498b @x2 @u3 @x4 @x5 @x6 @x7 @x8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_822951827b9dd3e4f469ed324bab498b @x2 @u3 @x4 @x5 @x6 @x7 @x8 @u9)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_822951827b9dd3e4f469ed324bab498b))
  :named FStar.WellFounded_pre_typing_Tm_arrow_822951827b9dd3e4f469ed324bab498b))
; interpretation_Tm_arrow_822951827b9dd3e4f469ed324bab498b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(127,23-135,46); use=FStar.WellFounded.fst(131,19-135,46)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_822951827b9dd3e4f469ed324bab498b @x1 @u2 @x3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=FStar.WellFounded.fst(127,23-135,46); use=FStar.WellFounded.fst(131,19-135,46)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x9 @x1)
          (HasType @x10 (Tm_refine_11dc41840b820d3ea81e32f0a3507b1c @u2 @x3 @x4 @x5 @x9 @x6 @x7)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x9) @x10)
          (FStar.WellFounded.acc
           @u8
           @x1
           (FStar.WellFounded.inverse_image @u8 @u2 @x1 @x3 @x4 @x5)
           @x9)))
        :pattern ((ApplyTT (ApplyTT @x0 @x9) @x10))
        :qid FStar.WellFounded_interpretation_Tm_arrow_822951827b9dd3e4f469ed324bab498b.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(127,23-135,46); use=FStar.WellFounded.fst(131,19-135,46)
      (forall ((@x9 Term))
       (! (implies (HasType @x9 @x1) (IsTotFun (ApplyTT @x0 @x9)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.WellFounded_interpretation_Tm_arrow_822951827b9dd3e4f469ed324bab498b.2))))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_822951827b9dd3e4f469ed324bab498b @x1 @u2 @x3 @x4 @x5 @x6 @x7 @u8)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_822951827b9dd3e4f469ed324bab498b))
  :named FStar.WellFounded_interpretation_Tm_arrow_822951827b9dd3e4f469ed324bab498b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.inverse_image@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((FStar.WellFounded.inverse_image @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_9b344ce101fbd29521b3e1e9db9be329))
  :named @kick_partial_app_9b344ce101fbd29521b3e1e9db9be329))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok @u0) @x1) @x2)
       @x3)
      @x4))
    :pattern ((FStar.WellFounded.__proj__AccIntro__item__access_smaller @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_eb1bbc5dfc2ebf68d8238424f414cd6f))
  :named @kick_partial_app_eb1bbc5dfc2ebf68d8238424f414cd6f))

; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (r_b: FStar.WellFounded.binrel b)
;   (f: (_: a -> b))
;   (r_b_wf: FStar.WellFounded.well_founded r_b)
;   (x: a)
;   (acc_r_b: FStar.WellFounded.acc r_b (f x))
;   (aux:
;   (x: a -> acc_r_b: FStar.WellFounded.acc r_b (f x) {acc_r_b << acc_r_b}
;       -> Prims.Tot (FStar.WellFounded.acc (FStar.WellFounded.inverse_image r_b f) x))).
;   (* - Could not prove post-condition *)
;   forall (y: a) (p: Prims.squash (FStar.WellFounded.inverse_image r_b f y x)).
;     (* - Could not prove post-condition *)
;     forall (b: Prims.squash (r_b (f y) (f x))) (any_result: FStar.WellFounded.acc r_b (f y)).
;       acc_r_b.access_smaller (f y) p == any_result ==> acc_r_b.access_smaller (f y) p << acc_r_b
; Context: While encoding a query
; While typechecking the top-level declaration ‘let inverse_image_wf’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (Tm_type b))
       (HasType @x2 (FStar.WellFounded.binrel b @x1))
       (HasType @x3 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 a b))
       (HasType @x4 (FStar.WellFounded.well_founded b @x1 @x2))
       (HasType @x5 @x0)
       (HasType @x6 (FStar.WellFounded.acc b @x1 @x2 (ApplyTT @x3 @x5)))
       (HasType @x7 (Tm_arrow_822951827b9dd3e4f469ed324bab498b @x0 b @x1 @x2 @x3 @x5 @x6 a)))
      ;; def=FStar.WellFounded.fst(134,6-135,46); use=FStar.WellFounded.fst(134,6-135,46)
      (forall ((@x8 Term) (@x9 Term))
       (! (implies
         (and
          (HasType @x8 @x0)
          (HasType
           @x9
           (Prims.squash
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.inverse_image@tok a b) @x0) @x1) @x2)
               @x3)
              @x8)
             @x5))))
         ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.fst(135,8-135,46)
         (forall ((@x10 Term))
          (! (implies
            (HasType @x10 (Prims.squash (ApplyTT (ApplyTT @x2 (ApplyTT @x3 @x8)) (ApplyTT @x3 @x5))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(135,8-135,46)
            (forall ((@x11 Term))
             (! (implies
               (and
                (HasType @x11 (FStar.WellFounded.acc b @x1 @x2 (ApplyTT @x3 @x8)))
                ;; def=FStar.WellFounded.fst(131,23-135,46); use=FStar.WellFounded.fst(135,8-135,46)
                (=
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok b) @x1)
                      @x2)
                     (ApplyTT @x3 @x5))
                    @x6)
                   (ApplyTT @x3 @x8))
                  @x9)
                 @x11))
               ;; def=FStar.WellFounded.fst(134,6-135,46); use=FStar.WellFounded.fst(135,14-135,46)
               (or
                label_1
                ;; def=FStar.WellFounded.fst(134,6-135,46); use=FStar.WellFounded.fst(135,14-135,46)
                (Valid
                 ;; def=FStar.WellFounded.fst(134,6-135,46); use=FStar.WellFounded.fst(135,14-135,46)
                 (Prims.precedes
                  b
                  b
                  (FStar.WellFounded.acc b @x1 @x2 (ApplyTT @x3 @x8))
                  (FStar.WellFounded.acc b @x1 @x2 (ApplyTT @x3 @x5))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok b) @x1)
                       @x2)
                      (ApplyTT @x3 @x5))
                     @x6)
                    (ApplyTT @x3 @x8))
                   @x9)
                  @x6))))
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

; QUERY ID: (FStar.WellFounded.inverse_image_wf, 1)
; STATUS: unsat
