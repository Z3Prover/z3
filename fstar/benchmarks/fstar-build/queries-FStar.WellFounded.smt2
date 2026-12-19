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
(declare-fun
 FStar.WellFounded.__proj__AccIntro__item__access_smaller
 (Universe Term Term Term Term)
 Term)
(declare-fun FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok (Universe) Term)
; Constructor
(declare-fun FStar.WellFounded.acc (Universe Term Term Term) Term)
; token
(declare-fun FStar.WellFounded.acc@tok (Universe) Term)
(declare-fun FStar.WellFounded.binrel (Universe Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; projectee: acc r x -> Prims.GTot (y: a -> _: squash (r y x) -> acc r y)
(declare-fun Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe (Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; y: a -> _: squash (r y x) -> acc r y
(declare-fun Tm_arrow_a9e85a3918e66f51367761b28deb0e14 (Term Term Term Universe) Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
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
; Equation for FStar.WellFounded.binrel
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,4-27,10); use=FStar.WellFounded.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.WellFounded.binrel @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.WellFounded.binrel @u0 @x1))
    :qid equation_FStar.WellFounded.binrel))
  :named equation_FStar.WellFounded.binrel))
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
; kinding_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe
;;; Fact-ids: Name FStar.WellFounded.__proj__AccIntro__item__access_smaller; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,11-38,63); use=FStar.WellFounded.fst(37,11-38,63)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe))
  :named kinding_Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe))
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
(declare-fun uu___397 () Universe)
; universe local constant
(declare-fun uu___396 () Universe)
; aa : Type (Type)
(declare-fun x_6a3f3ea015f8f952ac28a4611d0d8f4a_2 () Term)
; binder_x_6a3f3ea015f8f952ac28a4611d0d8f4a_2
;;; Fact-ids: 
(assert
 (! (HasType x_6a3f3ea015f8f952ac28a4611d0d8f4a_2 (Tm_type uu___397))
  :named binder_x_6a3f3ea015f8f952ac28a4611d0d8f4a_2))
; r : FStar.WellFounded.binrel aa (FStar.WellFounded.binrel aa)
(declare-fun x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3 () Term)
; binder_x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3
   (FStar.WellFounded.binrel uu___397 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2))
  :named binder_x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3))
; p : _: aa -> Type (_: aa -> Type)
(declare-fun x_b6e505d762ffd7cdda4de0b2870dfe66_4 () Term)
; _: aa -> Type
(declare-fun Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 (Universe Universe) Term)
; kinding_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-50,55); use=FStar.WellFounded.fst(50,45-50,55)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 @u0 @u1)
     (Tm_type (U_max (U_succ @u0) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 @u0 @u1)
       (Tm_type (U_max (U_succ @u0) @u1))))
    :qid kinding_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2))
  :named kinding_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-50,55); use=FStar.WellFounded.fst(50,45-50,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 @u2 @u3)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2))
  :named FStar.WellFounded_pre_typing_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2))
; interpretation_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-50,55); use=FStar.WellFounded.fst(50,45-50,55)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 @u1 @u2))
     (and
      ;; def=FStar.WellFounded.fst(50,16-50,55); use=FStar.WellFounded.fst(50,45-50,55)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2)
         (HasType (ApplyTT @x0 @x3) (Tm_type @u1)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 @u1 @u2)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2))
  :named FStar.WellFounded_interpretation_Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2))
; binder_x_b6e505d762ffd7cdda4de0b2870dfe66_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_b6e505d762ffd7cdda4de0b2870dfe66_4
   (Tm_arrow_ce6926bf3d7f42eb16235a808c911ef2 uu___396 uu___397))
  :named binder_x_b6e505d762ffd7cdda4de0b2870dfe66_4))
; f : x: aa -> _: (y: aa -> _: Prims.squash (r y x) -> p y) -> p x (x: aa -> _: (y: aa -> _: Prims.squash (r y x) -> p y) -> p x)
(declare-fun x_ab44d1c0c5b92a30bb83699226e173c9_5 () Term)
; y: aa -> _: squash (r y x) -> p y
(declare-fun Tm_arrow_6b49605c3f3f48edf047bcb42018f559 (Term Universe Universe) Term)
; kinding_Tm_arrow_6b49605c3f3f48edf047bcb42018f559
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (HasType (Tm_arrow_6b49605c3f3f48edf047bcb42018f559 @x0 @u1 @u2) (Tm_type (U_max @u2 @u1)))
    :pattern
     ((HasType (Tm_arrow_6b49605c3f3f48edf047bcb42018f559 @x0 @u1 @u2) (Tm_type (U_max @u2 @u1))))
    :qid kinding_Tm_arrow_6b49605c3f3f48edf047bcb42018f559))
  :named kinding_Tm_arrow_6b49605c3f3f48edf047bcb42018f559))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6b49605c3f3f48edf047bcb42018f559 @x2 @u3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_6b49605c3f3f48edf047bcb42018f559 @x2 @u3 @u4)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_6b49605c3f3f48edf047bcb42018f559))
  :named FStar.WellFounded_pre_typing_Tm_arrow_6b49605c3f3f48edf047bcb42018f559))
; interpretation_Tm_arrow_6b49605c3f3f48edf047bcb42018f559
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6b49605c3f3f48edf047bcb42018f559 @x1 @u2 @u3))
     (and
      ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2)
          (HasType
           @x5
           (Prims.squash (ApplyTT (ApplyTT x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3 @x4) @x1))))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) (ApplyTT x_b6e505d762ffd7cdda4de0b2870dfe66_4 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_6b49605c3f3f48edf047bcb42018f559.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_6b49605c3f3f48edf047bcb42018f559.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6b49605c3f3f48edf047bcb42018f559 @x1 @u2 @u3)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_6b49605c3f3f48edf047bcb42018f559))
  :named FStar.WellFounded_interpretation_Tm_arrow_6b49605c3f3f48edf047bcb42018f559))
; x: aa -> _: (y: aa -> _: squash (r y x) -> p y) -> p x
(declare-fun Tm_arrow_337d6c85fa68698178fd2c81771b2046 (Universe Universe) Term)
; kinding_Tm_arrow_337d6c85fa68698178fd2c81771b2046
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_arrow_337d6c85fa68698178fd2c81771b2046 @u0 @u1) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_337d6c85fa68698178fd2c81771b2046 @u0 @u1) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_337d6c85fa68698178fd2c81771b2046))
  :named kinding_Tm_arrow_337d6c85fa68698178fd2c81771b2046))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_337d6c85fa68698178fd2c81771b2046 @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_337d6c85fa68698178fd2c81771b2046 @u2 @u3)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_337d6c85fa68698178fd2c81771b2046))
  :named FStar.WellFounded_pre_typing_Tm_arrow_337d6c85fa68698178fd2c81771b2046))
; interpretation_Tm_arrow_337d6c85fa68698178fd2c81771b2046
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_337d6c85fa68698178fd2c81771b2046 @u1 @u2))
     (and
      ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2)
          (HasType @x4 (Tm_arrow_6b49605c3f3f48edf047bcb42018f559 @x3 @u1 @u2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) (ApplyTT x_b6e505d762ffd7cdda4de0b2870dfe66_4 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_337d6c85fa68698178fd2c81771b2046.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.WellFounded_interpretation_Tm_arrow_337d6c85fa68698178fd2c81771b2046.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_337d6c85fa68698178fd2c81771b2046 @u1 @u2)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_337d6c85fa68698178fd2c81771b2046))
  :named FStar.WellFounded_interpretation_Tm_arrow_337d6c85fa68698178fd2c81771b2046))
; binder_x_ab44d1c0c5b92a30bb83699226e173c9_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_ab44d1c0c5b92a30bb83699226e173c9_5
   (Tm_arrow_337d6c85fa68698178fd2c81771b2046 uu___397 uu___396))
  :named binder_x_ab44d1c0c5b92a30bb83699226e173c9_5))
; x : aa (aa)
(declare-fun x_5a8fd168eadcd164129fa8f6dce29320_6 () Term)
; binder_x_5a8fd168eadcd164129fa8f6dce29320_6
;;; Fact-ids: 
(assert
 (! (HasType x_5a8fd168eadcd164129fa8f6dce29320_6 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2)
  :named binder_x_5a8fd168eadcd164129fa8f6dce29320_6))
; a : FStar.WellFounded.acc r x (FStar.WellFounded.acc r x)
(declare-fun x_f14d1b7397611d4c81e0bbc5e65fe952_7 () Term)
; binder_x_f14d1b7397611d4c81e0bbc5e65fe952_7
;;; Fact-ids: 
(assert
 (! (HasType
   x_f14d1b7397611d4c81e0bbc5e65fe952_7
   (FStar.WellFounded.acc
    uu___397
    x_6a3f3ea015f8f952ac28a4611d0d8f4a_2
    x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3
    x_5a8fd168eadcd164129fa8f6dce29320_6))
  :named binder_x_f14d1b7397611d4c81e0bbc5e65fe952_7))

; y: aa -> _: squash (r y x) -> p y
(declare-fun Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 (Term Term Term Term Universe Universe) Term)
; kinding_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (HasType
     (Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 @x0 @x1 @x2 @x3 @u4 @u5)
     (Tm_type (U_max @u5 @u4)))
    :pattern
     ((HasType
       (Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 @x0 @x1 @x2 @x3 @u4 @u5)
       (Tm_type (U_max @u5 @u4))))
    :qid kinding_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235))
  :named kinding_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@u6 Universe) (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 @x2 @x3 @x4 @x5 @u6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 @x2 @x3 @x4 @x5 @u6 @u7)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235))
  :named FStar.WellFounded_pre_typing_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235))
; interpretation_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 @x1 @x2 @x3 @x4 @u5 @u6))
     (and
      ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and (HasType @x7 @x1) (HasType @x8 (Prims.squash (ApplyTT (ApplyTT @x2 @x7) @x3))))
         (HasType (ApplyTT (ApplyTT @x0 @x7) @x8) (ApplyTT @x4 @x7)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.WellFounded_interpretation_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(50,16-51,48); use=FStar.WellFounded.fst(51,30-51,48)
      (forall ((@x7 Term))
       (! (implies (HasType @x7 @x1) (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.WellFounded_interpretation_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 @x1 @x2 @x3 @x4 @u5 @u6)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235))
  :named FStar.WellFounded_interpretation_Tm_arrow_94ebacf2b7a892ff71ad05d96e773235))
; x: aa -> _: (y: aa -> _: squash (r y x) -> p y) -> p x
(declare-fun Tm_arrow_fb10230a566a6124a7acb204147b36f8 (Term Term Term Universe Universe) Term)
; kinding_Tm_arrow_fb10230a566a6124a7acb204147b36f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (HasType
     (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x0 @x1 @x2 @u3 @u4)
     (Tm_type (U_max @u4 @u3)))
    :pattern
     ((HasType
       (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x0 @x1 @x2 @u3 @u4)
       (Tm_type (U_max @u4 @u3))))
    :qid kinding_Tm_arrow_fb10230a566a6124a7acb204147b36f8))
  :named kinding_Tm_arrow_fb10230a566a6124a7acb204147b36f8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x2 @x3 @x4 @u5 @u6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x2 @x3 @x4 @u5 @u6)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_fb10230a566a6124a7acb204147b36f8))
  :named FStar.WellFounded_pre_typing_Tm_arrow_fb10230a566a6124a7acb204147b36f8))
; interpretation_Tm_arrow_fb10230a566a6124a7acb204147b36f8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x1 @x2 @x3 @u4 @u5))
     (and
      ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 @x1)
          (HasType @x7 (Tm_arrow_94ebacf2b7a892ff71ad05d96e773235 @x1 @x2 @x6 @x3 @u4 @u5)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) (ApplyTT @x3 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.WellFounded_interpretation_Tm_arrow_fb10230a566a6124a7acb204147b36f8.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(50,16-51,56); use=FStar.WellFounded.fst(51,21-51,56)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_fb10230a566a6124a7acb204147b36f8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x1 @x2 @x3 @u4 @u5)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_fb10230a566a6124a7acb204147b36f8))
  :named FStar.WellFounded_interpretation_Tm_arrow_fb10230a566a6124a7acb204147b36f8))
(declare-fun Tm_refine_603b9b384a6640ed9af296350e9b5a75 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(52,22-54,53); use=FStar.WellFounded.fst(52,22-54,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_603b9b384a6640ed9af296350e9b5a75))
  :named refinement_kinding_Tm_refine_603b9b384a6640ed9af296350e9b5a75))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(52,22-54,53); use=FStar.WellFounded.fst(52,22-54,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.WellFounded.acc @u2 @x3 @x4 @x5))
      ;; def=FStar.WellFounded.fst(54,4-54,53); use=FStar.WellFounded.fst(54,4-54,53)
      ;; def=FStar.WellFounded.fst(54,4-54,53); use=FStar.WellFounded.fst(54,4-54,53)
      (Valid
       ;; def=FStar.WellFounded.fst(54,4-54,53); use=FStar.WellFounded.fst(54,4-54,53)
       (Prims.precedes
        @u2
        @u2
        (FStar.WellFounded.acc @u2 @x3 @x4 @x5)
        (FStar.WellFounded.acc
         @u2
         x_6a3f3ea015f8f952ac28a4611d0d8f4a_2
         x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3
         x_5a8fd168eadcd164129fa8f6dce29320_6)
        @x1
        x_f14d1b7397611d4c81e0bbc5e65fe952_7))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_603b9b384a6640ed9af296350e9b5a75))
  :named refinement_interpretation_Tm_refine_603b9b384a6640ed9af296350e9b5a75))
; haseq for Tm_refine_603b9b384a6640ed9af296350e9b5a75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(52,22-54,53); use=FStar.WellFounded.fst(52,22-54,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.WellFounded.acc @u0 @x1 @x2 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_603b9b384a6640ed9af296350e9b5a75))
  :named haseqTm_refine_603b9b384a6640ed9af296350e9b5a75))
(declare-fun FStar.WellFounded.fix_F (Universe Universe Term Term Term Term Term Term) Term)




; f: (x: aa -> _: (y: aa -> _: squash (r y x) -> p y) -> p x) -> x: aa -> a: acc r x {a << a}   -> Tot (p x)
(declare-fun Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f (Universe Universe) Term)
; kinding_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f))
  :named kinding_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f @u2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f @u2 @u3)))
    :qid FStar.WellFounded_pre_typing_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f))
  :named FStar.WellFounded_pre_typing_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f))
; interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f @u1 @u2))
     (and
      ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x5 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x6 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x3 @x4 @x5 @u1 @u2))
          (HasType @x7 @x3)
          (HasType @x8 (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u1 @x3 @x4 @x7)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
          (ApplyTT @x5 @x7)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f.2))
      ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (FStar.WellFounded.binrel @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f.3))
      ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x5 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f.4))
      ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x5 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x6 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x3 @x4 @x5 @u1 @u2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f.5))
      ;; def=FStar.WellFounded.fst(50,16-54,53); use=FStar.WellFounded.fst(50,19-54,53)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (FStar.WellFounded.binrel @u1 @x3))
          (HasType @x5 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
          (HasType @x6 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x3 @x4 @x5 @u1 @u2))
          (HasType @x7 @x3))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f @u1 @u2)))
    :qid FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f))
  :named FStar.WellFounded_interpretation_Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f))
(declare-fun FStar.WellFounded.fix_F@tok (Universe Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,8-50,13); use=FStar.WellFounded.fst(50,8-50,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.WellFounded.fst(50,8-50,13); use=FStar.WellFounded.fst(50,8-50,13)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.fix_F@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6)
        @x7)
       (FStar.WellFounded.fix_F @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.fix_F@tok @u0 @u1) @x2) @x3) @x4)
           @x5)
          @x6)
         @x7))
      :pattern ((FStar.WellFounded.fix_F @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_FStar.WellFounded.fix_F.1))
    :pattern ((FStar.WellFounded.fix_F@tok @u0 @u1))
    :qid token_correspondence_FStar.WellFounded.fix_F))
  :named token_correspondence_FStar.WellFounded.fix_F))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,8-50,13); use=FStar.WellFounded.fst(50,8-50,13)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.WellFounded.fix_F@tok @u0 @u1)
     (Tm_arrow_ff3d7cbaed08aed995a723e25ec3892f @u0 @u1))
    :pattern ((FStar.WellFounded.fix_F@tok @u0 @u1))
    :qid function_token_typing_FStar.WellFounded.fix_F))
  :named function_token_typing_FStar.WellFounded.fix_F))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(50,8-50,13); use=FStar.WellFounded.fst(50,8-50,13)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (FStar.WellFounded.binrel @u0 @x2))
      (HasType @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x5 (Tm_arrow_fb10230a566a6124a7acb204147b36f8 @x2 @x3 @x4 @u0 @u1))
      (HasType @x6 @x2)
      (HasType @x7 (Tm_refine_603b9b384a6640ed9af296350e9b5a75 @u0 @x2 @x3 @x6)))
     (HasType (FStar.WellFounded.fix_F @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7) (ApplyTT @x4 @x6)))
    :pattern ((FStar.WellFounded.fix_F @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_FStar.WellFounded.fix_F))
  :named typing_FStar.WellFounded.fix_F))
(declare-fun label_1 () Bool)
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
    :qid @kick_partial_app_6ba66e8a8af541f06c9ce612bafa670c))
  :named @kick_partial_app_6ba66e8a8af541f06c9ce612bafa670c))

; Encoding query formula : forall (y: aa) (h: Prims.squash (r y x)).
;   (* - Could not prove post-condition *)
;   forall (b: Prims.squash (r y x)) (any_result: FStar.WellFounded.acc r y).
;     a.access_smaller y h == any_result ==> a.access_smaller y h << a
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec fix_F’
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
   ;; def=FStar.WellFounded.fst(54,4-54,53); use=FStar.WellFounded.fst(54,4-54,53)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 x_6a3f3ea015f8f952ac28a4611d0d8f4a_2)
       (HasType
        @x1
        (Prims.squash
         (ApplyTT
          (ApplyTT x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3 @x0)
          x_5a8fd168eadcd164129fa8f6dce29320_6))))
      ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.fst(54,20-54,52)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (Prims.squash
           (ApplyTT
            (ApplyTT x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3 @x0)
            x_5a8fd168eadcd164129fa8f6dce29320_6)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.fst(54,20-54,52)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType
              @x3
              (FStar.WellFounded.acc
               uu___397
               x_6a3f3ea015f8f952ac28a4611d0d8f4a_2
               x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3
               @x0))
             ;; def=FStar.WellFounded.fst(52,22-54,53); use=FStar.WellFounded.fst(54,20-54,52)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok uu___397)
                    x_6a3f3ea015f8f952ac28a4611d0d8f4a_2)
                   x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3)
                  x_5a8fd168eadcd164129fa8f6dce29320_6)
                 x_f14d1b7397611d4c81e0bbc5e65fe952_7)
                @x0)
               @x1)
              @x3))
            ;; def=FStar.WellFounded.fst(54,4-54,53); use=FStar.WellFounded.fst(54,30-54,52)
            (or
             label_1
             ;; def=FStar.WellFounded.fst(54,4-54,53); use=FStar.WellFounded.fst(54,30-54,52)
             (Valid
              ;; def=FStar.WellFounded.fst(54,4-54,53); use=FStar.WellFounded.fst(54,30-54,52)
              (Prims.precedes
               uu___397
               uu___397
               (FStar.WellFounded.acc
                uu___397
                x_6a3f3ea015f8f952ac28a4611d0d8f4a_2
                x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3
                @x0)
               (FStar.WellFounded.acc
                uu___397
                x_6a3f3ea015f8f952ac28a4611d0d8f4a_2
                x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3
                x_5a8fd168eadcd164129fa8f6dce29320_6)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok uu___397)
                     x_6a3f3ea015f8f952ac28a4611d0d8f4a_2)
                    x_4e91ab3ce0fa3bd4772a309c7d4ff99c_3)
                   x_5a8fd168eadcd164129fa8f6dce29320_6)
                  x_f14d1b7397611d4c81e0bbc5e65fe952_7)
                 @x0)
                @x1)
               x_f14d1b7397611d4c81e0bbc5e65fe952_7))))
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

; QUERY ID: (FStar.WellFounded.fix_F, 1)
; STATUS: unsat
