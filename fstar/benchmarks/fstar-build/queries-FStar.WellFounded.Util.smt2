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

(declare-fun FStar.Pervasives.dfst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.dsnd (Universe Universe Term Term Term) Term)
(declare-fun FStar.WellFounded.Util.top (Universe) Term)
(declare-fun FStar.WellFounded.binrel (Universe Term) Term)
; Constructor
(declare-fun Prims.Mkdtuple2 (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@0 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@1 (Term) Universe)
; Projector
(declare-fun Prims.Mkdtuple2_@_1 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@_2 (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@a (Term) Term)
; Projector
(declare-fun Prims.Mkdtuple2_@b (Term) Term)
(declare-fun Prims.__proj__Mkdtuple2__item___1 (Universe Universe Term Term Term) Term)
(declare-fun Prims.__proj__Mkdtuple2__item___2 (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun Prims.dtuple2 (Universe Universe Term Term) Term)
; token
(declare-fun Prims.dtuple2@tok (Universe Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_abs_be99144e0f629bfaddb440dfa6e88732 (Universe) Term)
; _: a -> Prims.GTot Type
(declare-fun Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa (Term Universe Universe) Term)
; a: Type -> Type
(declare-fun Tm_arrow_df79840c93a8fc75fd7fb82d080330bf (Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; Discriminator definition
(define-fun is-Prims.Mkdtuple2 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 266)
  (=
   __@x0
   (Prims.Mkdtuple2
    (Prims.Mkdtuple2_@0 __@x0)
    (Prims.Mkdtuple2_@1 __@x0)
    (Prims.Mkdtuple2_@a __@x0)
    (Prims.Mkdtuple2_@b __@x0)
    (Prims.Mkdtuple2_@_1 __@x0)
    (Prims.Mkdtuple2_@_2 __@x0)))))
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
; interpretation_Tm_arrow_df79840c93a8fc75fd7fb82d080330bf
;;; Fact-ids: Name Prims.pure_post; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-282,22); use=Prims.fst(282,18-282,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_df79840c93a8fc75fd7fb82d080330bf @u1))
     (and
      ;; def=Prims.fst(281,39-282,22); use=Prims.fst(282,18-282,36)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (HasType (ApplyTT @x0 @x2) (Tm_type @u1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Prims_interpretation_Tm_arrow_df79840c93a8fc75fd7fb82d080330bf.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_df79840c93a8fc75fd7fb82d080330bf @u1)))
    :qid Prims_interpretation_Tm_arrow_df79840c93a8fc75fd7fb82d080330bf))
  :named Prims_interpretation_Tm_arrow_df79840c93a8fc75fd7fb82d080330bf))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 266 (Term_constr_id (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Prims.Mkdtuple2))
  :named constructor_distinct_Prims.Mkdtuple2))
; Constructor distinct
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 257 (Term_constr_id (Prims.dtuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Prims.dtuple2))
  :named constructor_distinct_Prims.dtuple2))
; data constructor typing elim
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x7 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 (ApplyTT @x8 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid data_elim_Prims.Mkdtuple2))
  :named data_elim_Prims.Mkdtuple2))
; data constructor typing intro
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x3 @u2 @u1))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 (ApplyTT @x4 @x5)))
     (HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel @u0 (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6) (Prims.dtuple2 @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Prims.Mkdtuple2@tok))
  :named data_typing_intro_Prims.Mkdtuple2@tok))
; Equation for FStar.Pervasives.dfst
;;; Fact-ids: Name FStar.Pervasives.dfst; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(589,4-589,8); use=FStar.Pervasives.fsti(589,4-589,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4)
     (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.dfst))
  :named equation_FStar.Pervasives.dfst))
; Equation for FStar.Pervasives.dsnd
;;; Fact-ids: Name FStar.Pervasives.dsnd; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(593,4-593,8); use=FStar.Pervasives.fsti(593,4-593,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4)
     (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.dsnd))
  :named equation_FStar.Pervasives.dsnd))
; Equation for FStar.WellFounded.Util.top
;;; Fact-ids: Name FStar.WellFounded.Util.top; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(35,4-35,7); use=FStar.WellFounded.Util.fsti(35,4-35,7)
  (forall ((@u0 Universe))
   (! (=
     (FStar.WellFounded.Util.top @u0)
     (Prims.dtuple2 (U_succ @u0) @u0 (Tm_type @u0) (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u0)))
    :pattern ((FStar.WellFounded.Util.top @u0))
    :qid equation_FStar.WellFounded.Util.top))
  :named equation_FStar.WellFounded.Util.top))
; Equation for FStar.WellFounded.binrel
;;; Fact-ids: Name FStar.WellFounded.binrel; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(27,4-27,10); use=FStar.WellFounded.fst(27,4-27,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.WellFounded.binrel @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.WellFounded.binrel @u0 @x1))
    :qid equation_FStar.WellFounded.binrel))
  :named equation_FStar.WellFounded.binrel))
; fresh token
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 258 (Term_constr_id (Prims.dtuple2@tok @u0 @u1)))
    :pattern ((Prims.dtuple2@tok @u0 @u1))
    :qid fresh_token_Prims.dtuple2@tok))
  :named fresh_token_Prims.dtuple2@tok))
; inversion axiom
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5))
     (and
      (is-Prims.Mkdtuple2 @x1)
      (= @u2 (Prims.Mkdtuple2_@0 @x1))
      (= @u3 (Prims.Mkdtuple2_@1 @x1))
      (= @x4 (Prims.Mkdtuple2_@a @x1))
      (= @x5 (Prims.Mkdtuple2_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Prims.dtuple2 @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Prims.dtuple2))
  :named fuel_guarded_inversion_Prims.dtuple2))
; function token typing
;;; Fact-ids: Name FStar.WellFounded.Util.top; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(35,4-35,7); use=FStar.WellFounded.Util.fsti(35,4-35,7)
  (forall ((@u0 Universe))
   (! (HasType (FStar.WellFounded.Util.top @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.WellFounded.Util.top @u0))
    :qid function_token_typing_FStar.WellFounded.Util.top))
  :named function_token_typing_FStar.WellFounded.Util.top))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; interpretation_Tm_abs_be99144e0f629bfaddb440dfa6e88732
;;; Fact-ids: Name FStar.WellFounded.Util.top; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(35,11-35,12); use=FStar.WellFounded.Util.fsti(35,20-35,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (= (ApplyTT (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u1) @x0) @x0)
    :pattern ((ApplyTT (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u1) @x0))
    :qid interpretation_Tm_abs_be99144e0f629bfaddb440dfa6e88732))
  :named interpretation_Tm_abs_be99144e0f629bfaddb440dfa6e88732))
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! (and
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Prims.dtuple2@tok @u0 @u1))
     :pattern ((Prims.dtuple2@tok @u0 @u1))
     :qid kinding_Prims.dtuple2@tok))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2))
     :qid kinding_Prims.dtuple2@tok.1))
   ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x2 (Tm_type @u0))
       (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0)))
      (HasType (Prims.dtuple2 @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
     :qid kinding_Prims.dtuple2@tok.2)))
  :named kinding_Prims.dtuple2@tok))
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
; kinding_Tm_arrow_df79840c93a8fc75fd7fb82d080330bf
;;; Fact-ids: Name Prims.pure_post; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-282,22); use=Prims.fst(282,18-282,36)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_df79840c93a8fc75fd7fb82d080330bf @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_df79840c93a8fc75fd7fb82d080330bf @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_df79840c93a8fc75fd7fb82d080330bf))
  :named kinding_Tm_arrow_df79840c93a8fc75fd7fb82d080330bf))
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
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___1; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,16-472,18); use=Prims.fst(472,16-472,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4) (Prims.Mkdtuple2_@_1 @x4))
    :pattern ((Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Prims.Mkdtuple2_@_1))
  :named proj_equation_Prims.Mkdtuple2_@_1))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,25-472,27); use=Prims.fst(472,25-472,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4) (Prims.Mkdtuple2_@_2 @x4))
    :pattern ((Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_Prims.Mkdtuple2_@_2))
  :named proj_equation_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@0 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u0)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@0))
  :named projection_inverse_Prims.Mkdtuple2_@0))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @u1)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@1))
  :named projection_inverse_Prims.Mkdtuple2_@1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_1 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x4)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_1))
  :named projection_inverse_Prims.Mkdtuple2_@_1))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@_2 (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x5)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@_2))
  :named projection_inverse_Prims.Mkdtuple2_@_2))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@a (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x2)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@a))
  :named projection_inverse_Prims.Mkdtuple2_@a))
; Projection inverse
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (Prims.Mkdtuple2_@b (Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5)) @x3)
    :pattern ((Prims.Mkdtuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Prims.Mkdtuple2_@b))
  :named projection_inverse_Prims.Mkdtuple2_@b))
; subterm ordering
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,4-472,13); use=Prims.fst(472,4-472,13)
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
      (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
      (Prims.dtuple2 @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Prims.Mkdtuple2 @u1 @u2 @x3 @x4 @x5 @x6)
       (Prims.dtuple2 @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Prims.Mkdtuple2))
  :named subterm_ordering_Prims.Mkdtuple2))
; name-token correspondence
;;; Fact-ids: Name Prims.dtuple2; Namespace Prims; Name Prims.Mkdtuple2; Namespace Prims
(assert
 (! ;; def=Prims.fst(471,5-471,12); use=Prims.fst(471,5-471,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3) (Prims.dtuple2 @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Prims.dtuple2@tok @u0 @u1) @x2) @x3))
    :pattern ((Prims.dtuple2 @u0 @u1 @x2 @x3))
    :qid token_correspondence_Prims.dtuple2@tok))
  :named token_correspondence_Prims.dtuple2@tok))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.dfst; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(589,4-589,8); use=FStar.Pervasives.fsti(589,4-589,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.dfst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.dfst))
  :named typing_FStar.Pervasives.dfst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.dsnd; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(593,4-593,8); use=FStar.Pervasives.fsti(593,4-593,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType
      (FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4)
      (ApplyTT @x3 (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((FStar.Pervasives.dsnd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.dsnd))
  :named typing_FStar.Pervasives.dsnd))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.Util.top; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(35,4-35,7); use=FStar.WellFounded.Util.fsti(35,4-35,7)
  (forall ((@u0 Universe))
   (! (HasType (FStar.WellFounded.Util.top @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.WellFounded.Util.top @u0))
    :qid typing_FStar.WellFounded.Util.top))
  :named typing_FStar.WellFounded.Util.top))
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
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___1; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,16-472,18); use=Prims.fst(472,16-472,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.__proj__Mkdtuple2__item___1))
  :named typing_Prims.__proj__Mkdtuple2__item___1))
; free var typing
;;; Fact-ids: Name Prims.__proj__Mkdtuple2__item___2; Namespace Prims
(assert
 (! ;; def=Prims.fst(472,25-472,27); use=Prims.fst(472,25-472,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
      (HasType @x4 (Prims.dtuple2 @u0 @u1 @x2 @x3)))
     (HasType
      (Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4)
      (ApplyTT @x3 (Prims.__proj__Mkdtuple2__item___1 @u0 @u1 @x2 @x3 @x4))))
    :pattern ((Prims.__proj__Mkdtuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Prims.__proj__Mkdtuple2__item___2))
  :named typing_Prims.__proj__Mkdtuple2__item___2))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; typing_Tm_abs_be99144e0f629bfaddb440dfa6e88732
;;; Fact-ids: Name FStar.WellFounded.Util.top; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(35,11-35,12); use=FStar.WellFounded.Util.fsti(35,20-35,21)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u0)
     (Tm_arrow_df79840c93a8fc75fd7fb82d080330bf @u0))
    :pattern ((Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u0))
    :qid typing_Tm_abs_be99144e0f629bfaddb440dfa6e88732))
  :named typing_Tm_abs_be99144e0f629bfaddb440dfa6e88732))
(push) ;; push{1
; universe local constant
(declare-fun uu___114 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)










; Encoding query formula : forall (a: Type) (r: FStar.WellFounded.binrel a).
;   (* - Could not prove post-condition *)
;   forall (t0: FStar.WellFounded.Util.top) (t1: FStar.WellFounded.Util.top).
;     (* - Could not prove post-condition *)
;     FStar.Pervasives.dfst t0 == a /\ FStar.Pervasives.dfst t1 == a ==>
;     Prims.has_type (FStar.Pervasives.dsnd t0) a /\
;     (forall (return_val: a).
;         return_val == FStar.Pervasives.dsnd t0 ==> Prims.has_type (FStar.Pervasives.dsnd t1) a)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_binrel’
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
      (and (HasType @x0 (Tm_type uu___114)) (HasType @x1 (FStar.WellFounded.binrel uu___114 @x0)))
      ;; def=FStar.WellFounded.Util.fsti(40,6-41,57); use=FStar.WellFounded.Util.fsti(40,6-41,57)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (FStar.WellFounded.Util.top uu___114))
          (HasType @x3 (FStar.WellFounded.Util.top uu___114))
          ;; def=FStar.WellFounded.Util.fsti(41,8-41,18); use=FStar.WellFounded.Util.fsti(41,8-41,18)
          (=
           (FStar.Pervasives.dfst
            (U_succ uu___114)
            uu___114
            (Tm_type uu___114)
            (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___114)
            @x2)
           @x0)
          ;; def=FStar.WellFounded.Util.fsti(41,22-41,32); use=FStar.WellFounded.Util.fsti(41,22-41,32)
          (=
           (FStar.Pervasives.dfst
            (U_succ uu___114)
            uu___114
            (Tm_type uu___114)
            (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___114)
            @x3)
           @x0))
         ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fsti(41,8-41,57)
         (and
          ;; def=FStar.WellFounded.Util.fsti(41,38-41,47); use=FStar.WellFounded.Util.fsti(41,38-41,47)
          (or
           label_1
           (HasType
            (FStar.Pervasives.dsnd
             (U_succ uu___114)
             uu___114
             (Tm_type uu___114)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___114)
             @x2)
            @x0))
          ;; def=Prims.fst(322,2-322,58); use=FStar.WellFounded.Util.fsti(41,8-41,57)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 @x0)
              ;; def=Prims.fst(322,26-322,41); use=FStar.WellFounded.Util.fsti(41,8-41,57)
              (=
               @x4
               (FStar.Pervasives.dsnd
                (U_succ uu___114)
                uu___114
                (Tm_type uu___114)
                (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___114)
                @x2)))
             ;; def=FStar.WellFounded.Util.fsti(41,48-41,57); use=FStar.WellFounded.Util.fsti(41,48-41,57)
             (or
              label_2
              (HasType
               (FStar.Pervasives.dsnd
                (U_succ uu___114)
                uu___114
                (Tm_type uu___114)
                (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___114)
                @x3)
               @x0)))
            :qid @query.2))))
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

; QUERY ID: (FStar.WellFounded.Util.lift_binrel, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.WellFounded.Util.lift_binrel (Universe Term Term) Term)
(declare-fun FStar.WellFounded.Util.lift_binrel@tok (Universe) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_764f2be638c4a20479c0f3857adab70a (Universe Term Term) Term)
; t0: top -> t1: top -> prop
(declare-fun Tm_arrow_89e621144afd8932d5bb10198e447631 (Universe) Term)
; r: binrel a -> binrel top
(declare-fun Tm_arrow_92da2c624ebaf0be04efa89406c5d9af (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; interpretation_Tm_arrow_89e621144afd8932d5bb10198e447631
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(40,17-40,20); use=FStar.WellFounded.Util.fsti(40,17-40,20)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89e621144afd8932d5bb10198e447631 @u1))
     (and
      ;; def=FStar.WellFounded.Util.fsti(40,17-40,20); use=FStar.WellFounded.Util.fsti(40,17-40,20)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (FStar.WellFounded.Util.top @u1))
          (HasType @x3 (FStar.WellFounded.Util.top @u1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_89e621144afd8932d5bb10198e447631.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.Util.fsti(40,17-40,20); use=FStar.WellFounded.Util.fsti(40,17-40,20)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (FStar.WellFounded.Util.top @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_89e621144afd8932d5bb10198e447631.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89e621144afd8932d5bb10198e447631 @u1)))
    :qid FStar.WellFounded.Util_interpretation_Tm_arrow_89e621144afd8932d5bb10198e447631))
  :named FStar.WellFounded.Util_interpretation_Tm_arrow_89e621144afd8932d5bb10198e447631))
; interpretation_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(37,20-39,16); use=FStar.WellFounded.Util.fsti(37,20-39,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_92da2c624ebaf0be04efa89406c5d9af @u1))
     (and
      ;; def=FStar.WellFounded.Util.fsti(37,20-39,16); use=FStar.WellFounded.Util.fsti(37,20-39,16)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.WellFounded.binrel @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.WellFounded.binrel (U_succ @u1) (FStar.WellFounded.Util.top @u1))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.Util.fsti(37,20-39,16); use=FStar.WellFounded.Util.fsti(37,20-39,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_92da2c624ebaf0be04efa89406c5d9af @u1)))
    :qid FStar.WellFounded.Util_interpretation_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af))
  :named FStar.WellFounded.Util_interpretation_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af))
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
; Assumption: Prims.dtuple2__uu___haseq
;;; Fact-ids: Name Prims.dtuple2__uu___haseq; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_arrow_5b1c7f3f701f4c9bd877a4f9b4ec1dfa @x2 @u1 @u0))
        (forall ((@x4 Term) (@x5 Term))
         (! (implies
           (and (HasType @x4 @x2) (HasType @x5 (ApplyTT @x3 @x4)))
           (and (Valid (Prims.hasEq @u0 @x2)) (Valid (Prims.hasEq @u1 (ApplyTT @x3 @x4)))))
          :qid assumption_Prims.dtuple2__uu___haseq.2)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (Prims.dtuple2 @u0 @u1 @x2 @x3)))
      :qid assumption_Prims.dtuple2__uu___haseq.1))
    :qid assumption_Prims.dtuple2__uu___haseq))
  :named assumption_Prims.dtuple2__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.WellFounded.Util.lift_binrel
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(37,4-37,15); use=FStar.WellFounded.Util.fsti(37,4-37,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (Tm_abs_764f2be638c4a20479c0f3857adab70a @u0 @x1 @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid equation_FStar.WellFounded.Util.lift_binrel))
  :named equation_FStar.WellFounded.Util.lift_binrel))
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
; function token typing
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(37,4-37,15); use=FStar.WellFounded.Util.fsti(37,4-37,15)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.WellFounded.Util.lift_binrel@tok @u0)
     (Tm_arrow_92da2c624ebaf0be04efa89406c5d9af @u0))
    :pattern ((FStar.WellFounded.Util.lift_binrel@tok @u0))
    :qid function_token_typing_FStar.WellFounded.Util.lift_binrel))
  :named function_token_typing_FStar.WellFounded.Util.lift_binrel))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; interpretation_Tm_abs_764f2be638c4a20479c0f3857adab70a
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(41,8-41,57); use=FStar.WellFounded.Util.fsti(41,8-41,57)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_764f2be638c4a20479c0f3857adab70a @u2 @x3 @x4) @x0) @x1)
     (Prims.l_and
      (Prims.l_and
       (Prims.eq2
        (U_succ @u2)
        (Tm_type @u2)
        (FStar.Pervasives.dfst
         (U_succ @u2)
         @u2
         (Tm_type @u2)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
         @x0)
        @x3)
       (Prims.eq2
        (U_succ @u2)
        (Tm_type @u2)
        (FStar.Pervasives.dfst
         (U_succ @u2)
         @u2
         (Tm_type @u2)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
         @x1)
        @x3))
      (ApplyTT
       (ApplyTT
        @x4
        (FStar.Pervasives.dsnd
         (U_succ @u2)
         @u2
         (Tm_type @u2)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
         @x0))
       (FStar.Pervasives.dsnd
        (U_succ @u2)
        @u2
        (Tm_type @u2)
        (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
        @x1))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_764f2be638c4a20479c0f3857adab70a @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_764f2be638c4a20479c0f3857adab70a))
  :named interpretation_Tm_abs_764f2be638c4a20479c0f3857adab70a))
; kinding_Tm_arrow_89e621144afd8932d5bb10198e447631
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(40,17-40,20); use=FStar.WellFounded.Util.fsti(40,17-40,20)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_89e621144afd8932d5bb10198e447631 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_89e621144afd8932d5bb10198e447631 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_89e621144afd8932d5bb10198e447631))
  :named kinding_Tm_arrow_89e621144afd8932d5bb10198e447631))
; kinding_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(37,20-39,16); use=FStar.WellFounded.Util.fsti(37,20-39,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_92da2c624ebaf0be04efa89406c5d9af @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_92da2c624ebaf0be04efa89406c5d9af @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af))
  :named kinding_Tm_arrow_92da2c624ebaf0be04efa89406c5d9af))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(37,4-37,15); use=FStar.WellFounded.Util.fsti(37,4-37,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.WellFounded.Util.fsti(37,4-37,15); use=FStar.WellFounded.Util.fsti(37,4-37,15)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2)
       (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
      :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
      :qid token_correspondence_FStar.WellFounded.Util.lift_binrel.1))
    :pattern ((FStar.WellFounded.Util.lift_binrel@tok @u0))
    :qid token_correspondence_FStar.WellFounded.Util.lift_binrel))
  :named token_correspondence_FStar.WellFounded.Util.lift_binrel))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(37,4-37,15); use=FStar.WellFounded.Util.fsti(37,4-37,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.WellFounded.binrel @u0 @x1)))
     (HasType
      (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
      (FStar.WellFounded.binrel (U_succ @u0) (FStar.WellFounded.Util.top @u0))))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid typing_FStar.WellFounded.Util.lift_binrel))
  :named typing_FStar.WellFounded.Util.lift_binrel))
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
; typing_Tm_abs_764f2be638c4a20479c0f3857adab70a
;;; Fact-ids: Name FStar.WellFounded.Util.lift_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fsti(41,8-41,57); use=FStar.WellFounded.Util.fsti(41,8-41,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_764f2be638c4a20479c0f3857adab70a @u0 @x1 @x2)
     (Tm_arrow_89e621144afd8932d5bb10198e447631 @u0))
    :pattern ((Tm_abs_764f2be638c4a20479c0f3857adab70a @u0 @x1 @x2))
    :qid typing_Tm_abs_764f2be638c4a20479c0f3857adab70a))
  :named typing_Tm_abs_764f2be638c4a20479c0f3857adab70a))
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
(declare-fun uu___77 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid @kick_partial_app_f9fbd53123cf2e818308a4659c0f55d2))
  :named @kick_partial_app_f9fbd53123cf2e818308a4659c0f55d2))
; Encoding query formula : forall (a: Type) (r: FStar.WellFounded.binrel a) (y: a) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     r y x /\
;     (forall (pure_result: Prims.unit).
;         FStar.WellFounded.Util.lift_binrel r (| a, y |) (| a, x |) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let intro_lift_binrel’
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
       (HasType @x0 (Tm_type uu___77))
       (HasType @x1 (FStar.WellFounded.binrel uu___77 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.WellFounded.Util.fst(6,14-6,19); use=FStar.WellFounded.Util.fst(8,4-8,6)
          (Valid
           ;; def=FStar.WellFounded.Util.fst(6,14-6,19); use=FStar.WellFounded.Util.fst(8,4-8,6)
           (ApplyTT (ApplyTT @x1 @x2) @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.WellFounded.Util.fst(8,4-8,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.WellFounded.Util.fst(7,13-7,48); use=FStar.WellFounded.Util.fst(8,4-8,6)
              (or
               label_2
               ;; def=FStar.WellFounded.Util.fst(7,13-7,48); use=FStar.WellFounded.Util.fst(8,4-8,6)
               (Valid
                ;; def=FStar.WellFounded.Util.fst(7,13-7,48); use=FStar.WellFounded.Util.fst(8,4-8,6)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok uu___77) @x0) @x1)
                  (Prims.Mkdtuple2
                   (U_succ uu___77)
                   uu___77
                   (Tm_type uu___77)
                   (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___77)
                   @x0
                   @x2))
                 (Prims.Mkdtuple2
                  (U_succ uu___77)
                  uu___77
                  (Tm_type uu___77)
                  (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___77)
                  @x0
                  @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(8,4-8,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(8,4-8,6)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(8,4-8,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(8,4-8,6)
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

; QUERY ID: (FStar.WellFounded.Util.intro_lift_binrel, 1)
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
; universe local constant
(declare-fun uu___112 () Universe)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid @kick_partial_app_61b880787d9a4c519a574232781293e0))
  :named @kick_partial_app_61b880787d9a4c519a574232781293e0))




; Encoding query formula : forall (a: Type)
;   (r: FStar.WellFounded.binrel a)
;   (y: FStar.WellFounded.Util.top)
;   (x: a)
;   (_: Prims.squash (FStar.WellFounded.Util.lift_binrel r y (| a, x |))).
;   (* - Could not prove post-condition *)
;   FStar.Pervasives.dfst y == a ==> Prims.has_type (FStar.Pervasives.dsnd y) a
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.WellFounded.Util.elim_lift_binrel’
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
   ;; def=FStar.WellFounded.Util.fsti(48,0-51,41); use=FStar.WellFounded.Util.fsti(48,0-51,41)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___112))
       (HasType @x1 (FStar.WellFounded.binrel uu___112 @x0))
       (HasType @x2 (FStar.WellFounded.Util.top uu___112))
       (HasType @x3 @x0)
       (HasType
        @x4
        (Prims.squash
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok uu___112) @x0) @x1) @x2)
          (Prims.Mkdtuple2
           (U_succ uu___112)
           uu___112
           (Tm_type uu___112)
           (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
           @x0
           @x3))))
       ;; def=FStar.WellFounded.Util.fsti(51,13-51,24); use=FStar.WellFounded.Util.fsti(51,13-51,24)
       (=
        (FStar.Pervasives.dfst
         (U_succ uu___112)
         uu___112
         (Tm_type uu___112)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
         @x2)
        @x0))
      ;; def=FStar.WellFounded.Util.fsti(51,30-51,38); use=FStar.WellFounded.Util.fsti(51,30-51,38)
      (or
       label_1
       (HasType
        (FStar.Pervasives.dsnd
         (U_succ uu___112)
         uu___112
         (Tm_type uu___112)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
         @x2)
        @x0)))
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

; QUERY ID: (FStar.WellFounded.Util.elim_lift_binrel, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___112 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid @kick_partial_app_61b880787d9a4c519a574232781293e0))
  :named @kick_partial_app_61b880787d9a4c519a574232781293e0))











; Encoding query formula : forall (a: Type) (r: FStar.WellFounded.binrel a) (y: FStar.WellFounded.Util.top) (x: a).
;   (forall (_: Prims.squash (FStar.WellFounded.Util.lift_binrel r y (| a, x |))).
;       (* - Could not prove post-condition *)
;       FStar.Pervasives.dfst y == a ==> Prims.has_type (FStar.Pervasives.dsnd y) a) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       FStar.WellFounded.Util.lift_binrel r y (| a, x |) /\
;       (forall (pure_result: Prims.unit).
;           FStar.Pervasives.dfst y == a /\ r (FStar.Pervasives.dsnd y) x ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let elim_lift_binrel’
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
       (HasType @x0 (Tm_type uu___112))
       (HasType @x1 (FStar.WellFounded.binrel uu___112 @x0))
       (HasType @x2 (FStar.WellFounded.Util.top uu___112))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.WellFounded.Util.fst(14,4-14,6); use=FStar.WellFounded.Util.fst(14,4-14,6)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType
            @x4
            (Prims.squash
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok uu___112) @x0) @x1)
               @x2)
              (Prims.Mkdtuple2
               (U_succ uu___112)
               uu___112
               (Tm_type uu___112)
               (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
               @x0
               @x3))))
           ;; def=FStar.WellFounded.Util.fst(13,13-13,24); use=FStar.WellFounded.Util.fst(14,4-14,6)
           (=
            (FStar.Pervasives.dfst
             (U_succ uu___112)
             uu___112
             (Tm_type uu___112)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
             @x2)
            @x0))
          ;; def=FStar.WellFounded.Util.fst(13,30-13,38); use=FStar.WellFounded.Util.fst(13,30-13,38)
          (or
           label_1
           (HasType
            (FStar.Pervasives.dsnd
             (U_succ uu___112)
             uu___112
             (Tm_type uu___112)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
             @x2)
            @x0)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.WellFounded.Util.fst(12,14-12,40); use=FStar.WellFounded.Util.fst(14,4-14,6)
           (Valid
            ;; def=FStar.WellFounded.Util.fst(12,14-12,40); use=FStar.WellFounded.Util.fst(14,4-14,6)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok uu___112) @x0) @x1)
              @x2)
             (Prims.Mkdtuple2
              (U_succ uu___112)
              uu___112
              (Tm_type uu___112)
              (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
              @x0
              @x3)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.WellFounded.Util.fst(14,4-14,6)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=FStar.WellFounded.Util.fst(13,13-13,24); use=FStar.WellFounded.Util.fst(14,4-14,6)
               (or
                label_3
                ;; def=FStar.WellFounded.Util.fst(13,13-13,24); use=FStar.WellFounded.Util.fst(14,4-14,6)
                (=
                 (FStar.Pervasives.dfst
                  (U_succ uu___112)
                  uu___112
                  (Tm_type uu___112)
                  (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
                  @x2)
                 @x0))
               ;; def=FStar.WellFounded.Util.fst(13,28-13,40); use=FStar.WellFounded.Util.fst(14,4-14,6)
               (or
                label_4
                ;; def=FStar.WellFounded.Util.fst(13,28-13,40); use=FStar.WellFounded.Util.fst(14,4-14,6)
                (Valid
                 ;; def=FStar.WellFounded.Util.fst(13,28-13,40); use=FStar.WellFounded.Util.fst(14,4-14,6)
                 (ApplyTT
                  (ApplyTT
                   @x1
                   (FStar.Pervasives.dsnd
                    (U_succ uu___112)
                    uu___112
                    (Tm_type uu___112)
                    (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___112)
                    @x2))
                  @x3))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(14,4-14,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(14,4-14,6)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(14,4-14,6)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.WellFounded.Util.fst(14,4-14,6)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x4 @x5)))
            :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.WellFounded.Util.elim_lift_binrel, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___83 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid @kick_partial_app_c820f95bd01a70aba35dd80e2bada8ec))
  :named @kick_partial_app_c820f95bd01a70aba35dd80e2bada8ec))






; Encoding query formula : forall (a: Type)
;   (r: FStar.WellFounded.binrel a)
;   (x: FStar.WellFounded.Util.top)
;   (y: FStar.WellFounded.Util.top)
;   (p: Prims.squash (FStar.WellFounded.Util.lift_binrel r x y)).
;   Prims.has_type (FStar.Pervasives.dsnd x) a /\
;   (forall (return_val: a).
;       return_val == FStar.Pervasives.dsnd x ==> Prims.has_type (FStar.Pervasives.dsnd y) a)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.WellFounded.Util.lower_binrel’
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
   ;; def=FStar.WellFounded.Util.fsti(53,0-57,23); use=FStar.WellFounded.Util.fsti(53,0-57,23)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___83))
       (HasType @x1 (FStar.WellFounded.binrel uu___83 @x0))
       (HasType @x2 (FStar.WellFounded.Util.top uu___83))
       (HasType @x3 (FStar.WellFounded.Util.top uu___83))
       (HasType
        @x4
        (Prims.squash
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok uu___83) @x0) @x1) @x2)
          @x3))))
      ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fsti(53,21-57,23)
      (and
       ;; def=FStar.WellFounded.Util.fsti(57,6-57,14); use=FStar.WellFounded.Util.fsti(57,6-57,14)
       (or
        label_1
        (HasType
         (FStar.Pervasives.dsnd
          (U_succ uu___83)
          uu___83
          (Tm_type uu___83)
          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
          @x2)
         @x0))
       ;; def=Prims.fst(322,2-322,58); use=FStar.WellFounded.Util.fsti(53,21-57,23)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 @x0)
           ;; def=Prims.fst(322,26-322,41); use=FStar.WellFounded.Util.fsti(53,21-57,23)
           (=
            @x5
            (FStar.Pervasives.dsnd
             (U_succ uu___83)
             uu___83
             (Tm_type uu___83)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
             @x2)))
          ;; def=FStar.WellFounded.Util.fsti(57,15-57,23); use=FStar.WellFounded.Util.fsti(57,15-57,23)
          (or
           label_2
           (HasType
            (FStar.Pervasives.dsnd
             (U_succ uu___83)
             uu___83
             (Tm_type uu___83)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
             @x3)
            @x0)))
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

; QUERY ID: (FStar.WellFounded.Util.lower_binrel, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___83 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid @kick_partial_app_c820f95bd01a70aba35dd80e2bada8ec))
  :named @kick_partial_app_c820f95bd01a70aba35dd80e2bada8ec))










; Encoding query formula : forall (a: Type)
;   (r: FStar.WellFounded.binrel a)
;   (x: FStar.WellFounded.Util.top)
;   (y: FStar.WellFounded.Util.top)
;   (p: Prims.squash (FStar.WellFounded.Util.lift_binrel r x y)).
;   Prims.has_type (FStar.Pervasives.dsnd x) a /\
;   (forall (return_val: a).
;       return_val == FStar.Pervasives.dsnd x ==> Prims.has_type (FStar.Pervasives.dsnd y) a) /\
;   r (FStar.Pervasives.dsnd x) (FStar.Pervasives.dsnd y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lower_binrel’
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
       (HasType @x0 (Tm_type uu___83))
       (HasType @x1 (FStar.WellFounded.binrel uu___83 @x0))
       (HasType @x2 (FStar.WellFounded.Util.top uu___83))
       (HasType @x3 (FStar.WellFounded.Util.top uu___83))
       (HasType
        @x4
        (Prims.squash
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok uu___83) @x0) @x1) @x2)
          @x3))))
      ;; def=FStar.WellFounded.Util.fst(21,4-21,6); use=FStar.WellFounded.Util.fst(21,4-21,6)
      (and
       ;; def=FStar.WellFounded.Util.fst(20,6-20,14); use=FStar.WellFounded.Util.fst(20,6-20,14)
       (or
        label_1
        (HasType
         (FStar.Pervasives.dsnd
          (U_succ uu___83)
          uu___83
          (Tm_type uu___83)
          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
          @x2)
         @x0))
       ;; def=Prims.fst(322,2-322,58); use=FStar.WellFounded.Util.fst(21,4-21,6)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 @x0)
           ;; def=Prims.fst(322,26-322,41); use=FStar.WellFounded.Util.fst(21,4-21,6)
           (=
            @x5
            (FStar.Pervasives.dsnd
             (U_succ uu___83)
             uu___83
             (Tm_type uu___83)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
             @x2)))
          ;; def=FStar.WellFounded.Util.fst(20,15-20,23); use=FStar.WellFounded.Util.fst(20,15-20,23)
          (or
           label_2
           (HasType
            (FStar.Pervasives.dsnd
             (U_succ uu___83)
             uu___83
             (Tm_type uu___83)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
             @x3)
            @x0)))
         :qid @query.1))
       ;; def=FStar.WellFounded.Util.fst(20,4-20,23); use=FStar.WellFounded.Util.fst(21,4-21,6)
       (or
        label_3
        ;; def=FStar.WellFounded.Util.fst(20,4-20,23); use=FStar.WellFounded.Util.fst(21,4-21,6)
        (Valid
         ;; def=FStar.WellFounded.Util.fst(20,4-20,23); use=FStar.WellFounded.Util.fst(21,4-21,6)
         (ApplyTT
          (ApplyTT
           @x1
           (FStar.Pervasives.dsnd
            (U_succ uu___83)
            uu___83
            (Tm_type uu___83)
            (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
            @x2))
          (FStar.Pervasives.dsnd
           (U_succ uu___83)
           uu___83
           (Tm_type uu___83)
           (Tm_abs_be99144e0f629bfaddb440dfa6e88732 uu___83)
           @x3))))))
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

; QUERY ID: (FStar.WellFounded.Util.lower_binrel, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.false_elim (Universe Term Term) Term)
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
(declare-fun FStar.WellFounded.Util.lower_binrel (Universe Term Term Term Term Term) Term)
(declare-fun
 FStar.WellFounded.__proj__AccIntro__item__access_smaller
 (Universe Term Term Term Term)
 Term)
(declare-fun FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok (Universe) Term)
; Constructor
(declare-fun FStar.WellFounded.acc (Universe Term Term Term) Term)
; token
(declare-fun FStar.WellFounded.acc@tok (Universe) Term)
(declare-fun FStar.WellFounded.well_founded (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
; projectee: acc r x -> Prims.GTot (y: a -> _: Prims.squash (r y x) -> acc r y)
(declare-fun Tm_arrow_1ff53562e3ebb9a1e362721ced210ebe (Universe) Term)
; x: a -> acc r x
(declare-fun Tm_arrow_a2295da9a0f94cdf847738f811d0a4a2 (Term Universe Term) Term)
; y: a -> _: Prims.squash (r y x) -> acc r y
(declare-fun Tm_arrow_a9e85a3918e66f51367761b28deb0e14 (Term Term Term Universe) Term)
(declare-fun Tm_refine_f1ecc6ab6882a651504f328937700647 () Term)
; Discriminator definition
(define-fun is-FStar.WellFounded.AccIntro ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 114)
  (=
   __@x0
   (FStar.WellFounded.AccIntro
    (FStar.WellFounded.AccIntro_@0 __@x0)
    (FStar.WellFounded.AccIntro_@a __@x0)
    (FStar.WellFounded.AccIntro_@r __@x0)
    (FStar.WellFounded.AccIntro_@x __@x0)
    (FStar.WellFounded.AccIntro_@access_smaller __@x0)))))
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
    :qid @kick_partial_app_76610dfe789c9a6ac24b5a5aaa6a371d))
  :named @kick_partial_app_76610dfe789c9a6ac24b5a5aaa6a371d))
; kick_partial_app
;;; Fact-ids: Name FStar.WellFounded.Util.lower_binrel; Namespace FStar.WellFounded.Util
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid @kick_partial_app_a2bbf5d475fbceca7c648990d6eca900))
  :named @kick_partial_app_a2bbf5d475fbceca7c648990d6eca900))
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
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(38,4-38,12); use=FStar.WellFounded.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 114 (Term_constr_id (FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.WellFounded.AccIntro @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.WellFounded.AccIntro))
  :named constructor_distinct_FStar.WellFounded.AccIntro))
; Constructor distinct
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! ;; def=FStar.WellFounded.fst(37,5-37,8); use=FStar.WellFounded.fst(37,5-37,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 105 (Term_constr_id (FStar.WellFounded.acc @u0 @x1 @x2 @x3)))
    :pattern ((FStar.WellFounded.acc @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.WellFounded.acc))
  :named constructor_distinct_FStar.WellFounded.acc))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; Equation for FStar.WellFounded.Util.lower_binrel
;;; Fact-ids: Name FStar.WellFounded.Util.lower_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fst(16,4-16,16); use=FStar.WellFounded.Util.fst(16,4-16,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.WellFounded.Util.lower_binrel @u0 @x1 @x2 @x3 @x4 @x5) Tm_unit)
    :pattern ((FStar.WellFounded.Util.lower_binrel @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.WellFounded.Util.lower_binrel))
  :named equation_FStar.WellFounded.Util.lower_binrel))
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
; fresh token
;;; Fact-ids: Name FStar.WellFounded.acc; Namespace FStar.WellFounded; Name FStar.WellFounded.AccIntro; Namespace FStar.WellFounded
(assert
 (! (forall ((@u0 Universe))
   (! (= 106 (Term_constr_id (FStar.WellFounded.acc@tok @u0)))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; haseq for Tm_refine_f1ecc6ab6882a651504f328937700647
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f1ecc6ab6882a651504f328937700647))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_f1ecc6ab6882a651504f328937700647))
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
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(626,26-626,42); use=FStar.Pervasives.fsti(626,26-626,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff (HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647) false)
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f1ecc6ab6882a651504f328937700647))
    :qid refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
  :named refinement_interpretation_Tm_refine_f1ecc6ab6882a651504f328937700647))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! (HasType Tm_refine_f1ecc6ab6882a651504f328937700647 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f1ecc6ab6882a651504f328937700647))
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
;;; Fact-ids: Name FStar.Pervasives.false_elim; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(626,4-626,14); use=FStar.Pervasives.fsti(626,4-626,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Tm_refine_f1ecc6ab6882a651504f328937700647))
     (HasType (FStar.Pervasives.false_elim @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.false_elim @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.false_elim))
  :named typing_FStar.Pervasives.false_elim))
; free var typing
;;; Fact-ids: Name FStar.WellFounded.Util.lower_binrel; Namespace FStar.WellFounded.Util
(assert
 (! ;; def=FStar.WellFounded.Util.fst(16,4-16,16); use=FStar.WellFounded.Util.fst(16,4-16,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.WellFounded.binrel @u0 @x1))
      (HasType @x3 (FStar.WellFounded.Util.top @u0))
      (HasType @x4 (FStar.WellFounded.Util.top @u0))
      (HasType
       @x5
       (Prims.squash
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2) @x3)
         @x4))))
     (HasType
      (FStar.WellFounded.Util.lower_binrel @u0 @x1 @x2 @x3 @x4 @x5)
      (Prims.squash
       (ApplyTT
        (ApplyTT
         @x2
         (FStar.Pervasives.dsnd
          (U_succ @u0)
          @u0
          (Tm_type @u0)
          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u0)
          @x3))
        (FStar.Pervasives.dsnd
         (U_succ @u0)
         @u0
         (Tm_type @u0)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u0)
         @x4)))))
    :pattern ((FStar.WellFounded.Util.lower_binrel @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.WellFounded.Util.lower_binrel))
  :named typing_FStar.WellFounded.Util.lower_binrel))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named typing_Prims.bool))
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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


(declare-fun Tm_refine_ee2def782498c92f31b78c494c0091e1 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-28,36); use=FStar.WellFounded.Util.fst(28,16-28,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u0 @x1) (Tm_type (U_succ (U_unif 393))))
    :pattern
     ((HasType (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u0 @x1) (Tm_type (U_succ (U_unif 393)))))
    :qid refinement_kinding_Tm_refine_ee2def782498c92f31b78c494c0091e1))
  :named refinement_kinding_Tm_refine_ee2def782498c92f31b78c494c0091e1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-28,36); use=FStar.WellFounded.Util.fst(28,16-28,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.WellFounded.Util.top @u2))
      ;; def=FStar.WellFounded.Util.fst(28,23-28,34); use=FStar.WellFounded.Util.fst(28,23-28,34)
      (=
       (FStar.Pervasives.dfst
        (U_succ @u2)
        @u2
        (Tm_type @u2)
        (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
        @x1)
       @x3)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_ee2def782498c92f31b78c494c0091e1))
  :named refinement_interpretation_Tm_refine_ee2def782498c92f31b78c494c0091e1))
; haseq for Tm_refine_ee2def782498c92f31b78c494c0091e1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-28,36); use=FStar.WellFounded.Util.fst(28,16-28,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 393)) (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 393)) (FStar.WellFounded.Util.top @u0))))
    :pattern
     ((Valid
       (Prims.hasEq (U_succ (U_unif 393)) (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u0 @x1))))
    :qid haseqTm_refine_ee2def782498c92f31b78c494c0091e1))
  :named haseqTm_refine_ee2def782498c92f31b78c494c0091e1))




































(declare-fun Tm_refine_02a0c412c281e2671dd7fcfc112d13af (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(29,17-33,68); use=FStar.WellFounded.Util.fst(29,17-33,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_02a0c412c281e2671dd7fcfc112d13af @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_02a0c412c281e2671dd7fcfc112d13af @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_02a0c412c281e2671dd7fcfc112d13af))
  :named refinement_kinding_Tm_refine_02a0c412c281e2671dd7fcfc112d13af))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(29,17-33,68); use=FStar.WellFounded.Util.fst(29,17-33,68)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_02a0c412c281e2671dd7fcfc112d13af @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.WellFounded.acc
        @u2
        @x3
        @x4
        (FStar.Pervasives.dsnd
         (U_succ @u2)
         @u2
         (Tm_type @u2)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
         @x5)))
      ;; def=FStar.WellFounded.Util.fst(32,10-33,68); use=FStar.WellFounded.Util.fst(32,10-33,68)
      ;; def=FStar.WellFounded.Util.fst(32,10-33,68); use=FStar.WellFounded.Util.fst(32,10-33,68)
      (Valid
       ;; def=FStar.WellFounded.Util.fst(32,10-33,68); use=FStar.WellFounded.Util.fst(32,10-33,68)
       (Prims.precedes
        @u2
        @u2
        (FStar.WellFounded.acc
         @u2
         @x3
         @x4
         (FStar.Pervasives.dsnd
          (U_succ @u2)
          @u2
          (Tm_type @u2)
          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
          @x5))
        (FStar.WellFounded.acc
         @u2
         @x3
         @x4
         (FStar.Pervasives.dsnd
          (U_succ @u2)
          @u2
          (Tm_type @u2)
          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
          @x6))
        @x1
        @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_02a0c412c281e2671dd7fcfc112d13af @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_02a0c412c281e2671dd7fcfc112d13af))
  :named refinement_interpretation_Tm_refine_02a0c412c281e2671dd7fcfc112d13af))
; haseq for Tm_refine_02a0c412c281e2671dd7fcfc112d13af
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(29,17-33,68); use=FStar.WellFounded.Util.fst(29,17-33,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_02a0c412c281e2671dd7fcfc112d13af @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       @u0
       (FStar.WellFounded.acc
        @u0
        @x1
        @x2
        (FStar.Pervasives.dsnd
         (U_succ @u0)
         @u0
         (Tm_type @u0)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u0)
         @x3)))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_02a0c412c281e2671dd7fcfc112d13af @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_02a0c412c281e2671dd7fcfc112d13af))
  :named haseqTm_refine_02a0c412c281e2671dd7fcfc112d13af))
; y: top{dfst y == a} -> pf: acc r (dsnd y) {pf << pf} -> Tot (acc (lift_binrel r) y)
(declare-fun Tm_arrow_49aec0053f8234fda5db4f1a92483051 (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_49aec0053f8234fda5db4f1a92483051
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-33,68); use=FStar.WellFounded.Util.fst(28,16-33,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_arrow_49aec0053f8234fda5db4f1a92483051 @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ @u0)))
    :pattern
     ((HasType
       (Tm_arrow_49aec0053f8234fda5db4f1a92483051 @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_49aec0053f8234fda5db4f1a92483051))
  :named kinding_Tm_arrow_49aec0053f8234fda5db4f1a92483051))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-33,68); use=FStar.WellFounded.Util.fst(28,16-33,68)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_49aec0053f8234fda5db4f1a92483051 @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_49aec0053f8234fda5db4f1a92483051 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.WellFounded.Util_pre_typing_Tm_arrow_49aec0053f8234fda5db4f1a92483051))
  :named FStar.WellFounded.Util_pre_typing_Tm_arrow_49aec0053f8234fda5db4f1a92483051))
; interpretation_Tm_arrow_49aec0053f8234fda5db4f1a92483051
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-33,68); use=FStar.WellFounded.Util.fst(28,16-33,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_49aec0053f8234fda5db4f1a92483051 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.WellFounded.Util.fst(28,16-33,68); use=FStar.WellFounded.Util.fst(28,16-33,68)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u1 @x2))
          (HasType @x7 (Tm_refine_02a0c412c281e2671dd7fcfc112d13af @u1 @x2 @x3 @x6 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x6) @x7)
          (FStar.WellFounded.acc
           (U_succ @u1)
           (FStar.WellFounded.Util.top @u1)
           (FStar.WellFounded.Util.lift_binrel @u1 @x2 @x3)
           @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_49aec0053f8234fda5db4f1a92483051.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.Util.fst(28,16-33,68); use=FStar.WellFounded.Util.fst(28,16-33,68)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_49aec0053f8234fda5db4f1a92483051.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_49aec0053f8234fda5db4f1a92483051 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.WellFounded.Util_interpretation_Tm_arrow_49aec0053f8234fda5db4f1a92483051))
  :named FStar.WellFounded.Util_interpretation_Tm_arrow_49aec0053f8234fda5db4f1a92483051))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u0) @x1) @x2))
    :pattern ((FStar.WellFounded.Util.lift_binrel @u0 @x1 @x2))
    :qid @kick_partial_app_c928d415eaf81ccf0434e689cd542425))
  :named @kick_partial_app_c928d415eaf81ccf0434e689cd542425))






; y: a -> _: squash (r y (dsnd y)) -> acc r y
(declare-fun Tm_arrow_e3a727e2a485972b06b989be7f270b0f (Term Term Universe Term) Term)
; kinding_Tm_arrow_e3a727e2a485972b06b989be7f270b0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(25,44-33,67)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (HasType (Tm_arrow_e3a727e2a485972b06b989be7f270b0f @x0 @x1 @u2 @x3) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_e3a727e2a485972b06b989be7f270b0f @x0 @x1 @u2 @x3) (Tm_type @u2)))
    :qid kinding_Tm_arrow_e3a727e2a485972b06b989be7f270b0f))
  :named kinding_Tm_arrow_e3a727e2a485972b06b989be7f270b0f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(25,44-33,67)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e3a727e2a485972b06b989be7f270b0f @x2 @x3 @u4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e3a727e2a485972b06b989be7f270b0f @x2 @x3 @u4 @x5)))
    :qid FStar.WellFounded.Util_pre_typing_Tm_arrow_e3a727e2a485972b06b989be7f270b0f))
  :named FStar.WellFounded.Util_pre_typing_Tm_arrow_e3a727e2a485972b06b989be7f270b0f))
; interpretation_Tm_arrow_e3a727e2a485972b06b989be7f270b0f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(25,44-33,67)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e3a727e2a485972b06b989be7f270b0f @x1 @x2 @u3 @x4))
     (and
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(25,44-33,67)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          (HasType
           @x6
           (Prims.squash
            (ApplyTT
             (ApplyTT @x2 @x5)
             (FStar.Pervasives.dsnd
              (U_succ @u3)
              @u3
              (Tm_type @u3)
              (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u3)
              @x4)))))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) (FStar.WellFounded.acc @u3 @x1 @x2 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_e3a727e2a485972b06b989be7f270b0f.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(25,44-33,67)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_e3a727e2a485972b06b989be7f270b0f.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e3a727e2a485972b06b989be7f270b0f @x1 @x2 @u3 @x4)))
    :qid FStar.WellFounded.Util_interpretation_Tm_arrow_e3a727e2a485972b06b989be7f270b0f))
  :named FStar.WellFounded.Util_interpretation_Tm_arrow_e3a727e2a485972b06b989be7f270b0f))

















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














; y: top{dfst y == a} -> pf: acc r (dsnd y) -> Tot (acc (lift_binrel r) y)
(declare-fun Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 (Universe Term Term) Term)
; kinding_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-30,37); use=FStar.WellFounded.Util.fst(28,16-30,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84))
  :named kinding_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-30,37); use=FStar.WellFounded.Util.fst(28,16-30,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 @u2 @x3 @x4)))
    :qid FStar.WellFounded.Util_pre_typing_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84))
  :named FStar.WellFounded.Util_pre_typing_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84))
; interpretation_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(28,16-30,37); use=FStar.WellFounded.Util.fst(28,16-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 @u1 @x2 @x3))
     (and
      ;; def=FStar.WellFounded.Util.fst(28,16-30,37); use=FStar.WellFounded.Util.fst(28,16-30,37)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u1 @x2))
          (HasType
           @x5
           (FStar.WellFounded.acc
            @u1
            @x2
            @x3
            (FStar.Pervasives.dsnd
             (U_succ @u1)
             @u1
             (Tm_type @u1)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u1)
             @x4))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (FStar.WellFounded.acc
           (U_succ @u1)
           (FStar.WellFounded.Util.top @u1)
           (FStar.WellFounded.Util.lift_binrel @u1 @x2 @x3)
           @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.Util.fst(28,16-30,37); use=FStar.WellFounded.Util.fst(28,16-30,37)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_ee2def782498c92f31b78c494c0091e1 @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 @u1 @x2 @x3)))
    :qid FStar.WellFounded.Util_interpretation_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84))
  :named FStar.WellFounded.Util_interpretation_Tm_arrow_701aea1b43a2e1103def5e9931a9fe84))


(declare-fun Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(35,13-35,34); use=FStar.WellFounded.Util.fst(35,13-35,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 @u0 @x1) (Tm_type (U_succ (U_unif 505))))
    :pattern
     ((HasType (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 @u0 @x1) (Tm_type (U_succ (U_unif 505)))))
    :qid refinement_kinding_Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923))
  :named refinement_kinding_Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(35,13-35,34); use=FStar.WellFounded.Util.fst(35,13-35,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.WellFounded.Util.top @u2))
      ;; def=FStar.WellFounded.Util.fst(35,20-35,32); use=FStar.WellFounded.Util.fst(35,20-35,32)
      (not
       ;; def=FStar.WellFounded.Util.fst(35,20-35,32); use=FStar.WellFounded.Util.fst(35,20-35,32)
       (=
        (FStar.Pervasives.dfst
         (U_succ @u2)
         @u2
         (Tm_type @u2)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
         @x1)
        @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923))
  :named refinement_interpretation_Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923))
; haseq for Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(35,13-35,34); use=FStar.WellFounded.Util.fst(35,13-35,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 505)) (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 @u0 @x1)))
     (Valid (Prims.hasEq (U_succ (U_unif 505)) (FStar.WellFounded.Util.top @u0))))
    :pattern
     ((Valid
       (Prims.hasEq (U_succ (U_unif 505)) (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 @u0 @x1))))
    :qid haseqTm_refine_44bed2b7b9aae3962a0f106c9b1e8923))
  :named haseqTm_refine_44bed2b7b9aae3962a0f106c9b1e8923))




; y: top{~(dfst y == a)} -> acc (lift_binrel r) y
(declare-fun Tm_arrow_4b255307f9e4ef7b356baaf743529576 (Universe Term Term) Term)
; kinding_Tm_arrow_4b255307f9e4ef7b356baaf743529576
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(35,13-36,31); use=FStar.WellFounded.Util.fst(28,3-42,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_4b255307f9e4ef7b356baaf743529576 @u0 @x1 @x2) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_4b255307f9e4ef7b356baaf743529576 @u0 @x1 @x2) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_4b255307f9e4ef7b356baaf743529576))
  :named kinding_Tm_arrow_4b255307f9e4ef7b356baaf743529576))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(35,13-36,31); use=FStar.WellFounded.Util.fst(28,3-42,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_4b255307f9e4ef7b356baaf743529576 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_4b255307f9e4ef7b356baaf743529576 @u2 @x3 @x4)))
    :qid FStar.WellFounded.Util_pre_typing_Tm_arrow_4b255307f9e4ef7b356baaf743529576))
  :named FStar.WellFounded.Util_pre_typing_Tm_arrow_4b255307f9e4ef7b356baaf743529576))
; interpretation_Tm_arrow_4b255307f9e4ef7b356baaf743529576
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(35,13-36,31); use=FStar.WellFounded.Util.fst(28,3-42,17)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4b255307f9e4ef7b356baaf743529576 @u1 @x2 @x3))
     (and
      ;; def=FStar.WellFounded.Util.fst(35,13-36,31); use=FStar.WellFounded.Util.fst(28,3-42,17)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 @u1 @x2))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.WellFounded.acc
           (U_succ @u1)
           (FStar.WellFounded.Util.top @u1)
           (FStar.WellFounded.Util.lift_binrel @u1 @x2 @x3)
           @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_4b255307f9e4ef7b356baaf743529576.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4b255307f9e4ef7b356baaf743529576 @u1 @x2 @x3)))
    :qid FStar.WellFounded.Util_interpretation_Tm_arrow_4b255307f9e4ef7b356baaf743529576))
  :named FStar.WellFounded.Util_interpretation_Tm_arrow_4b255307f9e4ef7b356baaf743529576))


(declare-fun Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.WellFounded.Util.fst(40,6-42,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b7276f5406b534b1ef73ee3050c1bda0))
  :named refinement_kinding_Tm_refine_b7276f5406b534b1ef73ee3050c1bda0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.WellFounded.Util.fst(40,6-42,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Prims.fst(636,47-636,55); use=FStar.WellFounded.Util.fst(40,6-42,17)
      (iff
       ;; def=Prims.fst(636,38-636,39); use=FStar.WellFounded.Util.fst(40,6-42,17)
       (BoxBool_proj_0 @x1)
       ;; def=FStar.WellFounded.Util.fst(40,9-40,20); use=FStar.WellFounded.Util.fst(40,6-42,17)
       (=
        (FStar.Pervasives.dfst
         (U_succ @u2)
         @u2
         (Tm_type @u2)
         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 @u2)
         @x3)
        @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b7276f5406b534b1ef73ee3050c1bda0))
  :named refinement_interpretation_Tm_refine_b7276f5406b534b1ef73ee3050c1bda0))
; haseq for Tm_refine_b7276f5406b534b1ef73ee3050c1bda0
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(636,37-636,58); use=FStar.WellFounded.Util.fst(40,6-42,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 @u0 @x1 @x2))))
    :qid haseqTm_refine_b7276f5406b534b1ef73ee3050c1bda0))
  :named haseqTm_refine_b7276f5406b534b1ef73ee3050c1bda0))











; y: top -> p: squash (lift_binrel r y y) -> acc (lift_binrel r) y
(declare-fun Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf (Universe Term Term Term) Term)
; kinding_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(37,10-37,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0)))
    :pattern
     ((HasType (Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf @u0 @x1 @x2 @x3) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf))
  :named kinding_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(37,10-37,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf @u2 @x3 @x4 @x5)))
    :qid FStar.WellFounded.Util_pre_typing_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf))
  :named FStar.WellFounded.Util_pre_typing_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf))
; interpretation_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(37,10-37,18)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(37,10-37,18)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.WellFounded.Util.top @u1))
          (HasType
           @x6
           (Prims.squash
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok @u1) @x2) @x3) @x5)
             @x4))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (FStar.WellFounded.acc
           (U_succ @u1)
           (FStar.WellFounded.Util.top @u1)
           (FStar.WellFounded.Util.lift_binrel @u1 @x2 @x3)
           @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf.1))
      (IsTotFun @x0)
      ;; def=FStar.WellFounded.fst(38,38-38,52); use=FStar.WellFounded.Util.fst(37,10-37,18)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (FStar.WellFounded.Util.top @u1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.WellFounded.Util_interpretation_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf @u1 @x2 @x3 @x4)))
    :qid FStar.WellFounded.Util_interpretation_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf))
  :named FStar.WellFounded.Util_interpretation_Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf))
(declare-fun Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4 (Universe Term Term Term) Term)
; typing_Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(37,31-37,44); use=FStar.WellFounded.Util.fst(37,31-37,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4 @u0 @x1 @x2 @x3)
     (Tm_arrow_f46cb7316e0eac6e4cf011eddb8bc6bf @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4))
  :named typing_Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4))
; interpretation_Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(37,31-37,44); use=FStar.WellFounded.Util.fst(37,31-37,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4 @u2 @x3 @x4 @x5) @x0) @x1)
     (FStar.Pervasives.false_elim
      (U_succ @u2)
      (FStar.WellFounded.acc
       (U_succ @u2)
       (FStar.WellFounded.Util.top @u2)
       (FStar.WellFounded.Util.lift_binrel @u2 @x3 @x4)
       @x0)
      Tm_unit))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4 @u2 @x3 @x4 @x5) @x0) @x1))
    :qid interpretation_Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4))
  :named interpretation_Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4))




(declare-fun Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef (Universe Term Term) Term)
; typing_Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(37,10-37,45); use=FStar.WellFounded.Util.fst(37,10-37,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef @u0 @x1 @x2)
     (Tm_arrow_4b255307f9e4ef7b356baaf743529576 @u0 @x1 @x2))
    :pattern ((Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef @u0 @x1 @x2))
    :qid typing_Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef))
  :named typing_Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef))
; interpretation_Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.WellFounded.Util.fst(37,10-37,45); use=FStar.WellFounded.Util.fst(37,10-37,45)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef @u1 @x2 @x3) @x0)
     (FStar.WellFounded.AccIntro
      (U_succ @u1)
      (FStar.WellFounded.Util.top @u1)
      (FStar.WellFounded.Util.lift_binrel @u1 @x2 @x3)
      @x0
      (Tm_abs_20dd07969cf3194e53b66c47c7ce8ac4 @u1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef))
  :named interpretation_Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef))
; Encoding query formula : forall (a: Type) (r: FStar.WellFounded.binrel a) (wf_r: FStar.WellFounded.well_founded r).
;   (forall (y: FStar.WellFounded.Util.top{FStar.Pervasives.dfst y == a}).
;       (* - Subtyping check failed\n  - Expected type a got type y._1 *)
;       Prims.has_type (FStar.Pervasives.dsnd y) a) /\
;   (forall (y: FStar.WellFounded.Util.top{FStar.Pervasives.dfst y == a})
;       (pf: FStar.WellFounded.acc r (FStar.Pervasives.dsnd y))
;       (y: FStar.WellFounded.Util.top{FStar.Pervasives.dfst y == a}).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       Prims.has_type (FStar.Pervasives.dsnd y) a /\
;       (forall (pf: FStar.WellFounded.acc r (FStar.Pervasives.dsnd y)).
;           Prims.has_type (FStar.Pervasives.dsnd y) a /\
;           (forall (return_val: a).
;               return_val == FStar.Pervasives.dsnd y ==>
;               (forall (any_result: Type).
;                   FStar.WellFounded.acc r (FStar.Pervasives.dsnd y) == any_result ==>
;                   Prims.has_type (FStar.Pervasives.dsnd y) a)))) /\
;   (forall (y: FStar.WellFounded.Util.top{FStar.Pervasives.dfst y == a})
;       (pf: FStar.WellFounded.acc r (FStar.Pervasives.dsnd y))
;       (aux:
;       (
;             y: FStar.WellFounded.Util.top{FStar.Pervasives.dfst y == a} ->
;             pf: FStar.WellFounded.acc r (FStar.Pervasives.dsnd y) {pf << pf}
;           -> Prims.Tot (FStar.WellFounded.acc (FStar.WellFounded.Util.lift_binrel r) y))).
;       (* - Could not prove post-condition *)
;       forall (z: FStar.WellFounded.Util.top)
;         (p: Prims.squash (FStar.WellFounded.Util.lift_binrel r z y)).
;         (* - Could not prove post-condition *)
;         FStar.Pervasives.dfst z == a /\
;         (forall (any_result: FStar.WellFounded.Util.top).
;             z == any_result ==>
;             Prims.has_type (FStar.Pervasives.dsnd y) a /\
;             (forall (return_val: a).
;                 return_val == FStar.Pervasives.dsnd y ==>
;                 (forall (any_result:
;                     (y: a -> _: Prims.squash (r y (FStar.Pervasives.dsnd y))
;                         -> FStar.WellFounded.acc r y)).
;                     Prims.has_type (FStar.Pervasives.dsnd z) a /\
;                     (forall (return_val: a).
;                         return_val == FStar.Pervasives.dsnd z ==>
;                         (forall (b: Prims.squash (FStar.WellFounded.Util.lift_binrel r z y))
;                             (any_result:
;                             Prims.squash (r (FStar.Pervasives.dsnd z) (FStar.Pervasives.dsnd y)))
;                             (any_result: FStar.WellFounded.acc r (FStar.Pervasives.dsnd z)).
;                             pf.access_smaller (FStar.Pervasives.dsnd z)
;                               (FStar.WellFounded.Util.lower_binrel z y p) ==
;                             any_result ==>
;                             pf.access_smaller (FStar.Pervasives.dsnd z)
;                               (FStar.WellFounded.Util.lower_binrel z y p) <<
;                             pf)))))) /\
;   (forall (b:
;       (
;             y: FStar.WellFounded.Util.top{FStar.Pervasives.dfst y == a} ->
;             pf: FStar.WellFounded.acc r (FStar.Pervasives.dsnd y)
;           -> Prims.Tot (FStar.WellFounded.acc (FStar.WellFounded.Util.lift_binrel r) y))).
;       (forall (y: FStar.WellFounded.Util.top{~(FStar.Pervasives.dfst y == a)}).
;           (* - Could not prove post-condition *)
;           forall (y: FStar.WellFounded.Util.top)
;             (p: Prims.squash (FStar.WellFounded.Util.lift_binrel r y y)).
;             (* - Could not prove post-condition *) Prims.l_False) /\
;       (forall (any_result:
;           (y: FStar.WellFounded.Util.top{~(FStar.Pervasives.dfst y == a)}
;               -> FStar.WellFounded.acc (FStar.WellFounded.Util.lift_binrel r) y)).
;           (fun y ->
;               FStar.WellFounded.AccIntro (fun y _ -> FStar.Pervasives.false_elim ())
;               <:
;               FStar.WellFounded.acc (FStar.WellFounded.Util.lift_binrel r) y) ==
;           any_result ==>
;           (forall (x: FStar.WellFounded.Util.top).
;               (* - Could not prove post-condition *)
;               forall (any_result: b: Prims.bool{b <==> FStar.Pervasives.dfst x == a})
;                 (k:
;                 Prims.pure_post (FStar.WellFounded.acc (FStar.WellFounded.Util.lift_binrel r) x)).
;                 (forall (x: FStar.WellFounded.acc (FStar.WellFounded.Util.lift_binrel r) x).
;                     {:pattern Prims.guard_free (k x)}
;                     k x) ==>
;                 (any_result == true ==>
;                   FStar.Pervasives.dfst x == a /\
;                   (forall (any_result: FStar.WellFounded.Util.top).
;                       x == any_result ==> Prims.has_type (FStar.Pervasives.dsnd x) a)) /\
;                 (~(any_result = true) ==>
;                   (forall (b: Prims.bool). any_result == b ==> ~(FStar.Pervasives.dfst x == a))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_binrel_well_founded’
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
      ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.Util.fst(28,3-42,17)
      (and
       ;; def=FStar.WellFounded.Util.fst(28,3-42,17); use=FStar.WellFounded.Util.fst(28,3-42,17)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_ee2def782498c92f31b78c494c0091e1 a @x0))
          ;; def=FStar.WellFounded.Util.fst(29,26-29,34); use=FStar.WellFounded.Util.fst(29,26-29,34)
          (or
           label_1
           (HasType
            (FStar.Pervasives.dsnd
             (U_succ a)
             a
             (Tm_type a)
             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
             @x3)
            @x0)))
         :qid @query.1))
       ;; def=FStar.WellFounded.Util.fst(28,3-42,17); use=FStar.WellFounded.Util.fst(28,3-42,17)
       (forall ((@x3 Term) (@x4 Term) (@x5 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_ee2def782498c92f31b78c494c0091e1 a @x0))
           (HasType
            @x4
            (FStar.WellFounded.acc
             a
             @x0
             @x1
             (FStar.Pervasives.dsnd
              (U_succ a)
              a
              (Tm_type a)
              (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
              @x3)))
           (HasType @x5 (Tm_refine_ee2def782498c92f31b78c494c0091e1 a @x0)))
          ;; def=FStar.WellFounded.Util.fst(28,16-33,68); use=FStar.WellFounded.Util.fst(28,16-33,68)
          (and
           ;; def=FStar.WellFounded.Util.fst(29,26-29,34); use=FStar.WellFounded.Util.fst(29,26-29,34)
           (or
            label_2
            (HasType
             (FStar.Pervasives.dsnd
              (U_succ a)
              a
              (Tm_type a)
              (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
              @x5)
             @x0))
           ;; def=FStar.WellFounded.Util.fst(28,16-33,68); use=FStar.WellFounded.Util.fst(28,16-33,68)
           (forall ((@x6 Term))
            (! (implies
              (HasType
               @x6
               (FStar.WellFounded.acc
                a
                @x0
                @x1
                (FStar.Pervasives.dsnd
                 (U_succ a)
                 a
                 (Tm_type a)
                 (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                 @x5)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fst(29,17-33,68)
              (and
               ;; def=FStar.WellFounded.Util.fst(29,26-29,34); use=FStar.WellFounded.Util.fst(31,25-31,27)
               (or
                label_3
                (HasType
                 (FStar.Pervasives.dsnd
                  (U_succ a)
                  a
                  (Tm_type a)
                  (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                  @x5)
                 @x0))
               ;; def=Prims.fst(322,2-322,58); use=FStar.WellFounded.Util.fst(29,17-33,68)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 @x0)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.WellFounded.Util.fst(29,17-33,68)
                   (=
                    @x7
                    (FStar.Pervasives.dsnd
                     (U_succ a)
                     a
                     (Tm_type a)
                     (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                     @x5)))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(29,17-33,68)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (Tm_type a))
                      ;; def=Prims.fst(214,17-214,18); use=FStar.WellFounded.Util.fst(29,17-33,68)
                      (=
                       (FStar.WellFounded.acc
                        a
                        @x0
                        @x1
                        (FStar.Pervasives.dsnd
                         (U_succ a)
                         a
                         (Tm_type a)
                         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                         @x5))
                       @x8))
                     ;; def=FStar.WellFounded.Util.fst(29,26-29,34); use=FStar.WellFounded.Util.fst(29,17-29,19)
                     (or
                      label_4
                      (HasType
                       (FStar.Pervasives.dsnd
                        (U_succ a)
                        a
                        (Tm_type a)
                        (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                        @x3)
                       @x0)))
                    :qid @query.5)))
                 :qid @query.4))))
             :qid @query.3))))
         :qid @query.2))
       ;; def=FStar.WellFounded.Util.fst(28,3-42,17); use=FStar.WellFounded.Util.fst(28,3-42,17)
       (forall ((@x3 Term) (@x4 Term) (@x5 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_ee2def782498c92f31b78c494c0091e1 a @x0))
           (HasType
            @x4
            (FStar.WellFounded.acc
             a
             @x0
             @x1
             (FStar.Pervasives.dsnd
              (U_succ a)
              a
              (Tm_type a)
              (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
              @x3)))
           (HasType @x5 (Tm_arrow_49aec0053f8234fda5db4f1a92483051 a @x0 @x1 @x3 @x4)))
          ;; def=FStar.WellFounded.Util.fst(32,10-33,68); use=FStar.WellFounded.Util.fst(32,10-33,68)
          (forall ((@x6 Term) (@x7 Term))
           (! (implies
             (and
              (HasType @x6 (FStar.WellFounded.Util.top a))
              (HasType
               @x7
               (Prims.squash
                (ApplyTT
                 (ApplyTT (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok a) @x0) @x1) @x6)
                 @x3))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fst(33,12-33,67)
             (and
              ;; def=FStar.WellFounded.Util.fst(28,23-28,34); use=FStar.WellFounded.Util.fst(33,16-33,17)
              (or
               label_5
               ;; def=FStar.WellFounded.Util.fst(28,23-28,34); use=FStar.WellFounded.Util.fst(33,16-33,17)
               (=
                (FStar.Pervasives.dfst
                 (U_succ a)
                 a
                 (Tm_type a)
                 (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                 @x6)
                @x0))
              ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(33,12-33,67)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (FStar.WellFounded.Util.top a))
                  ;; def=FStar.WellFounded.Util.fst(28,17-32,26); use=FStar.WellFounded.Util.fst(33,12-33,67)
                  (= @x6 @x8))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fst(33,12-33,67)
                 (and
                  ;; def=FStar.WellFounded.Util.fst(29,26-29,34); use=FStar.WellFounded.Util.fst(33,19-33,21)
                  (or
                   label_6
                   (HasType
                    (FStar.Pervasives.dsnd
                     (U_succ a)
                     a
                     (Tm_type a)
                     (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                     @x3)
                    @x0))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.WellFounded.Util.fst(33,12-33,67)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType @x9 @x0)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.WellFounded.Util.fst(33,12-33,67)
                      (=
                       @x9
                       (FStar.Pervasives.dsnd
                        (U_succ a)
                        a
                        (Tm_type a)
                        (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                        @x3)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(33,12-33,67)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType @x10 (Tm_arrow_e3a727e2a485972b06b989be7f270b0f @x0 @x1 a @x3))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fst(33,12-33,67)
                        (and
                         ;; def=FStar.WellFounded.Util.fst(33,37-33,45); use=FStar.WellFounded.Util.fst(33,37-33,45)
                         (or
                          label_7
                          (HasType
                           (FStar.Pervasives.dsnd
                            (U_succ a)
                            a
                            (Tm_type a)
                            (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                            @x6)
                           @x0))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.WellFounded.Util.fst(33,12-33,67)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 @x0)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.WellFounded.Util.fst(33,12-33,67)
                             (=
                              @x11
                              (FStar.Pervasives.dsnd
                               (U_succ a)
                               a
                               (Tm_type a)
                               (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                               @x6)))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.Util.fst(33,12-33,67)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType
                                @x12
                                (Prims.squash
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok a) @x0)
                                    @x1)
                                   @x6)
                                  @x3)))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(33,12-33,67)
                               (forall ((@x13 Term))
                                (! (implies
                                  (HasType
                                   @x13
                                   (Prims.squash
                                    (ApplyTT
                                     (ApplyTT
                                      @x1
                                      (FStar.Pervasives.dsnd
                                       (U_succ a)
                                       a
                                       (Tm_type a)
                                       (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                       @x6))
                                     (FStar.Pervasives.dsnd
                                      (U_succ a)
                                      a
                                      (Tm_type a)
                                      (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                      @x3))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(33,12-33,67)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x14
                                       (FStar.WellFounded.acc
                                        a
                                        @x0
                                        @x1
                                        (FStar.Pervasives.dsnd
                                         (U_succ a)
                                         a
                                         (Tm_type a)
                                         (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                         @x6)))
                                      ;; def=FStar.WellFounded.Util.fst(29,17-33,68); use=FStar.WellFounded.Util.fst(33,12-33,67)
                                      (=
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok
                                              a)
                                             @x0)
                                            @x1)
                                           (FStar.Pervasives.dsnd
                                            (U_succ a)
                                            a
                                            (Tm_type a)
                                            (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                            @x3))
                                          @x4)
                                         (FStar.Pervasives.dsnd
                                          (U_succ a)
                                          a
                                          (Tm_type a)
                                          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                          @x6))
                                        (FStar.WellFounded.Util.lower_binrel a @x0 @x1 @x6 @x3 @x7))
                                       @x14))
                                     ;; def=FStar.WellFounded.Util.fst(32,10-33,68); use=FStar.WellFounded.Util.fst(33,18-33,67)
                                     (or
                                      label_8
                                      ;; def=FStar.WellFounded.Util.fst(32,10-33,68); use=FStar.WellFounded.Util.fst(33,18-33,67)
                                      (Valid
                                       ;; def=FStar.WellFounded.Util.fst(32,10-33,68); use=FStar.WellFounded.Util.fst(33,18-33,67)
                                       (Prims.precedes
                                        a
                                        a
                                        (FStar.WellFounded.acc
                                         a
                                         @x0
                                         @x1
                                         (FStar.Pervasives.dsnd
                                          (U_succ a)
                                          a
                                          (Tm_type a)
                                          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                          @x6))
                                        (FStar.WellFounded.acc
                                         a
                                         @x0
                                         @x1
                                         (FStar.Pervasives.dsnd
                                          (U_succ a)
                                          a
                                          (Tm_type a)
                                          (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                          @x3))
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (FStar.WellFounded.__proj__AccIntro__item__access_smaller@tok
                                               a)
                                              @x0)
                                             @x1)
                                            (FStar.Pervasives.dsnd
                                             (U_succ a)
                                             a
                                             (Tm_type a)
                                             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                             @x3))
                                           @x4)
                                          (FStar.Pervasives.dsnd
                                           (U_succ a)
                                           a
                                           (Tm_type a)
                                           (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                           @x6))
                                         (FStar.WellFounded.Util.lower_binrel a @x0 @x1 @x6 @x3 @x7))
                                        @x4))))
                                    :qid @query.14)))
                                 :qid @query.13)))
                              :qid @query.12)))
                           :qid @query.11))))
                       :qid @query.10)))
                    :qid @query.9))))
                :qid @query.8))))
            :qid @query.7)))
         :qid @query.6))
       ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.Util.fst(28,3-42,17)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_arrow_701aea1b43a2e1103def5e9931a9fe84 a @x0 @x1))
          ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fst(28,3-42,17)
          (and
           ;; def=FStar.WellFounded.Util.fst(28,3-42,17); use=FStar.WellFounded.Util.fst(28,3-42,17)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (Tm_refine_44bed2b7b9aae3962a0f106c9b1e8923 a @x0))
              ;; def=FStar.WellFounded.Util.fst(37,10-37,45); use=FStar.WellFounded.Util.fst(37,10-37,45)
              (forall ((@x5 Term) (@x6 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.WellFounded.Util.top a))
                  (HasType
                   @x6
                   (Prims.squash
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (ApplyTT (FStar.WellFounded.Util.lift_binrel@tok a) @x0) @x1)
                      @x5)
                     @x4))))
                 label_9)
                :qid @query.17)))
             :qid @query.16))
           ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(28,3-42,17)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (Tm_arrow_4b255307f9e4ef7b356baaf743529576 a @x0 @x1))
               ;; def=FStar.WellFounded.Util.fst(35,8-37,45); use=FStar.WellFounded.Util.fst(35,8-37,45)
               (= (Tm_abs_2ad32c28cb64ce0946c2ef7e59c98bef a @x0 @x1) @x4))
              ;; def=FStar.WellFounded.Util.fst(28,3-42,17); use=FStar.WellFounded.Util.fst(28,3-42,17)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 (FStar.WellFounded.Util.top a))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(40,6-42,17)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_refine_b7276f5406b534b1ef73ee3050c1bda0 a @x5 @x0))
                    ;; def=FStar.WellFounded.Util.fst(28,3-42,17); use=FStar.WellFounded.Util.fst(28,3-42,17)
                    (forall ((@x7 Term))
                     (! (implies
                       (and
                        (HasType
                         @x7
                         (Prims.pure_post
                          (U_succ a)
                          (FStar.WellFounded.acc
                           (U_succ a)
                           (FStar.WellFounded.Util.top a)
                           (FStar.WellFounded.Util.lift_binrel a @x0 @x1)
                           @x5)))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.WellFounded.Util.fst(40,6-42,17)
                        (forall ((@x8 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.WellFounded.Util.fst(40,6-42,17)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.WellFounded.Util.fst(40,6-42,17)
                           (ApplyTT @x7 @x8))
                          :pattern ((ApplyTT @x7 @x8))
                          :qid @query.22)))
                       ;; def=Prims.fst(355,2-355,39); use=FStar.WellFounded.Util.fst(40,6-42,17)
                       (and
                        (implies
                         ;; def=FStar.WellFounded.Util.fst(40,9-40,20); use=FStar.WellFounded.Util.fst(40,9-40,20)
                         (= @x6 (BoxBool true))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.WellFounded.Util.fst(40,6-42,17)
                         (and
                          ;; def=FStar.WellFounded.Util.fst(28,23-28,34); use=FStar.WellFounded.Util.fst(41,15-41,16)
                          (or
                           label_10
                           ;; def=FStar.WellFounded.Util.fst(28,23-28,34); use=FStar.WellFounded.Util.fst(41,15-41,16)
                           (=
                            (FStar.Pervasives.dfst
                             (U_succ a)
                             a
                             (Tm_type a)
                             (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                             @x5)
                            @x0))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.WellFounded.Util.fst(40,6-42,17)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 (FStar.WellFounded.Util.top a))
                              ;; def=FStar.WellFounded.Util.fst(28,17-39,10); use=FStar.WellFounded.Util.fst(40,6-42,17)
                              (= @x5 @x8))
                             ;; def=FStar.WellFounded.Util.fst(41,23-41,31); use=FStar.WellFounded.Util.fst(41,23-41,31)
                             (or
                              label_11
                              (HasType
                               (FStar.Pervasives.dsnd
                                (U_succ a)
                                a
                                (Tm_type a)
                                (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                @x5)
                               @x0)))
                            :qid @query.23))))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=FStar.WellFounded.Util.fst(40,6-42,17)
                         (not
                          ;; def=FStar.WellFounded.Util.fst(40,9-40,20); use=FStar.WellFounded.Util.fst(40,9-40,20)
                          (= @x6 (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=FStar.WellFounded.Util.fst(40,6-42,17)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.bool)
                             ;; def=FStar.WellFounded.Util.fst(40,9-42,17); use=FStar.WellFounded.Util.fst(40,9-42,17)
                             (= @x6 @x8))
                            ;; def=FStar.WellFounded.Util.fst(35,20-35,32); use=FStar.WellFounded.Util.fst(42,16-42,17)
                            (or
                             label_12
                             ;; def=FStar.WellFounded.Util.fst(35,20-35,32); use=FStar.WellFounded.Util.fst(42,16-42,17)
                             (not
                              ;; def=FStar.WellFounded.Util.fst(35,20-35,32); use=FStar.WellFounded.Util.fst(42,16-42,17)
                              (=
                               (FStar.Pervasives.dfst
                                (U_succ a)
                                a
                                (Tm_type a)
                                (Tm_abs_be99144e0f629bfaddb440dfa6e88732 a)
                                @x5)
                               @x0))))
                           :qid @query.24)))))
                      :qid @query.21)))
                   :qid @query.20)))
                :qid @query.19)))
             :qid @query.18))))
         :qid @query.15))))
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

; QUERY ID: (FStar.WellFounded.Util.lift_binrel_well_founded, 1)
; STATUS: unsat
