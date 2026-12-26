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

(declare-fun FStar.Fin.in_ (Universe Term Term) Term)
(declare-fun FStar.Fin.under (Term) Term)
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
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a -> Prims.bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9a97b1e6b8592dc7d674835070a48bbc (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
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
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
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
; Equation for FStar.Fin.in_
;;; Fact-ids: Name FStar.Fin.in_; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(58,4-58,7); use=FStar.Fin.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Fin.in_ @u0 @x1 @x2) (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
    :pattern ((FStar.Fin.in_ @u0 @x1 @x2))
    :qid equation_FStar.Fin.in_))
  :named equation_FStar.Fin.in_))
; Equation for FStar.Fin.under
;;; Fact-ids: Name FStar.Fin.under; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(46,4-46,9); use=FStar.Fin.fsti(46,4-46,9)
  (forall ((@x0 Term))
   (! (= (FStar.Fin.under @x0) (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
    :pattern ((FStar.Fin.under @x0))
    :qid equation_FStar.Fin.under))
  :named equation_FStar.Fin.under))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_9a97b1e6b8592dc7d674835070a48bbc
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named haseqTm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.List.Tot.Base.existsb; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(253,22-256,18); use=FStar.List.Tot.Base.fst(256,8-256,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(585,11-585,17); use=FStar.Seq.Properties.fsti(585,11-585,17)
      (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(585,21-585,33); use=FStar.Seq.Properties.fsti(585,21-585,33)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_interpretation_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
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
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(36,48-36,55); use=FStar.Seq.Base.fsti(36,48-36,55)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(585,2-585,36); use=FStar.Seq.Properties.fsti(585,2-585,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
  :named refinement_kinding_Tm_refine_9a97b1e6b8592dc7d674835070a48bbc))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,41-36,57); use=FStar.Seq.Base.fsti(36,41-36,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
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
;;; Fact-ids: Name FStar.Fin.in_; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(58,4-58,7); use=FStar.Fin.fsti(58,4-58,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Fin.in_ @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Fin.in_ @u0 @x1 @x2))
    :qid typing_FStar.Fin.in_))
  :named typing_FStar.Fin.in_))
; free var typing
;;; Fact-ids: Name FStar.Fin.under; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(46,4-46,9); use=FStar.Fin.fsti(46,4-46,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.Fin.under @x0) (Tm_type U_zero)))
    :pattern ((FStar.Fin.under @x0))
    :qid typing_FStar.Fin.under))
  :named typing_FStar.Fin.under))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(declare-fun uu___176 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type)
;   (s: FStar.Seq.Base.seq a)
;   (p: (_: a -> Prims.bool))
;   (i: FStar.Fin.under (FStar.Seq.Base.length s))
;   (_: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.prop).
;     (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(None? _) /\ ~(Some? _) ==> Prims.l_False) /\
;     (_ == FStar.Pervasives.Native.None ==>
;       (forall (k: Prims.nat{i <= k /\ k < FStar.Seq.Base.length s}).
;           (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length s}\n    got type k: Prims.nat{i <= k /\ k < FStar.Seq.Base.length s} *)
;           i <= k /\ k < FStar.Seq.Base.length s ==> k < FStar.Seq.Base.length s))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Fin.find’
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
   ;; def=FStar.Fin.fsti(61,0-67,34); use=FStar.Fin.fsti(61,0-67,34)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___176))
       (HasType @x1 (FStar.Seq.Base.seq uu___176 @x0))
       (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 uu___176))
       (HasType @x3 (FStar.Fin.under (FStar.Seq.Base.length uu___176 @x0 @x1)))
       (HasType @x4 (FStar.Pervasives.Native.option U_zero (FStar.Fin.in_ uu___176 @x0 @x1))))
      ;; def=FStar.Fin.fsti(61,14-62,27); use=FStar.Fin.fsti(61,14-62,27)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.prop))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Fin.fsti(61,14-62,27)
          (forall ((@x6 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fsti(61,14-62,27)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fsti(61,14-62,27)
             (ApplyTT @x5 @x6))
            :pattern ((ApplyTT @x5 @x6))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fsti(61,14-62,27)
         (and
          (implies
           ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fsti(61,14-62,27)
           (and
            ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fsti(61,14-62,27)
            (not
             ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fsti(61,14-62,27)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_None U_zero (FStar.Fin.in_ uu___176 @x0 @x1) @x4)))
            ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fsti(61,14-62,27)
            (not
             ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fsti(61,14-62,27)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_Some U_zero (FStar.Fin.in_ uu___176 @x0 @x1) @x4))))
           label_1)
          (implies
           ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fsti(61,14-62,27)
           (= @x4 (FStar.Pervasives.Native.None U_zero (FStar.Fin.in_ uu___176 @x0 @x1)))
           ;; def=FStar.Fin.fsti(64,15-66,54); use=FStar.Fin.fsti(61,14-62,27)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc uu___176 @x3 @x0 @x1))
               ;; def=FStar.Fin.fsti(65,42-65,48); use=FStar.Fin.fsti(61,14-62,27)
               (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x6))
               ;; def=FStar.Fin.fsti(65,52-65,66); use=FStar.Fin.fsti(61,14-62,27)
               (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length uu___176 @x0 @x1))))
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fsti(65,83-65,84)
              (or
               label_2
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fsti(61,14-62,27)
               (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length uu___176 @x0 @x1)))))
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

; QUERY ID: (FStar.Fin.find, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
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
; universe local constant
(declare-fun uu___440 () Universe)
; a : Type (Type)
(declare-fun x_c3bb949bb239f2ce5b3ef70d53003747_1 () Term)
; binder_x_c3bb949bb239f2ce5b3ef70d53003747_1
;;; Fact-ids: 
(assert
 (! (HasType x_c3bb949bb239f2ce5b3ef70d53003747_1 (Tm_type uu___440))
  :named binder_x_c3bb949bb239f2ce5b3ef70d53003747_1))
; s : FStar.Seq.Base.seq a (FStar.Seq.Base.seq a)
(declare-fun x_c0787aacee102fecb89011df40ba9bec_2 () Term)
; binder_x_c0787aacee102fecb89011df40ba9bec_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_c0787aacee102fecb89011df40ba9bec_2
   (FStar.Seq.Base.seq uu___440 x_c3bb949bb239f2ce5b3ef70d53003747_1))
  :named binder_x_c0787aacee102fecb89011df40ba9bec_2))
; p : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_1f832c318e8f0fcdead14c22db407dd7_3 () Term)
; _: a -> bool
(declare-fun Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a (Universe) Term)
; kinding_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(36,15-36,51); use=FStar.Fin.fst(36,42-36,51)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a))
  :named kinding_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(36,15-36,51); use=FStar.Fin.fst(36,42-36,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a @u2)))
    :qid FStar.Fin_pre_typing_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a))
  :named FStar.Fin_pre_typing_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a))
; interpretation_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(36,15-36,51); use=FStar.Fin.fst(36,42-36,51)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a @u1))
     (and
      ;; def=FStar.Fin.fst(36,15-36,51); use=FStar.Fin.fst(36,42-36,51)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_c3bb949bb239f2ce5b3ef70d53003747_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Fin_interpretation_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a @u1)))
    :qid FStar.Fin_interpretation_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a))
  :named FStar.Fin_interpretation_Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a))
; binder_x_1f832c318e8f0fcdead14c22db407dd7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_1f832c318e8f0fcdead14c22db407dd7_3
   (Tm_arrow_2cd98e0863919c5d7c45a0f9b8f4b17a uu___440))
  :named binder_x_1f832c318e8f0fcdead14c22db407dd7_3))
; i : FStar.Fin.under (FStar.Seq.Base.length s) (FStar.Fin.under (FStar.Seq.Base.length s))
(declare-fun x_a4dc5377c11e51df5f875186a5915edf_4 () Term)
; binder_x_a4dc5377c11e51df5f875186a5915edf_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_a4dc5377c11e51df5f875186a5915edf_4
   (FStar.Fin.under
    (FStar.Seq.Base.length
     uu___440
     x_c3bb949bb239f2ce5b3ef70d53003747_1
     x_c0787aacee102fecb89011df40ba9bec_2)))
  :named binder_x_a4dc5377c11e51df5f875186a5915edf_4))

(declare-fun Tm_refine_58f42b8de11224e0de423035b29f7783 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_58f42b8de11224e0de423035b29f7783 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_58f42b8de11224e0de423035b29f7783 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_58f42b8de11224e0de423035b29f7783))
  :named refinement_kinding_Tm_refine_58f42b8de11224e0de423035b29f7783))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_58f42b8de11224e0de423035b29f7783 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Fin.under (FStar.Seq.Base.length @u2 @x3 @x4)))
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      (Valid
       ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Subtraction (FStar.Seq.Base.length @u2 @x3 @x4) @x1)
        (Prims.op_Subtraction
         (FStar.Seq.Base.length
          @u2
          x_c3bb949bb239f2ce5b3ef70d53003747_1
          x_c0787aacee102fecb89011df40ba9bec_2)
         x_a4dc5377c11e51df5f875186a5915edf_4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_58f42b8de11224e0de423035b29f7783 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_58f42b8de11224e0de423035b29f7783))
  :named refinement_interpretation_Tm_refine_58f42b8de11224e0de423035b29f7783))
; haseq for Tm_refine_58f42b8de11224e0de423035b29f7783
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_58f42b8de11224e0de423035b29f7783 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_58f42b8de11224e0de423035b29f7783 @u0 @x1 @x2))))
    :qid haseqTm_refine_58f42b8de11224e0de423035b29f7783))
  :named haseqTm_refine_58f42b8de11224e0de423035b29f7783))
(declare-fun FStar.Fin.find (Universe Term Term Term Term) Term)



(declare-fun Tm_refine_7fc55e440e238a7ffb444db13e751091 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(62,11-62,27); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7fc55e440e238a7ffb444db13e751091))
  :named refinement_kinding_Tm_refine_7fc55e440e238a7ffb444db13e751091))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(62,11-62,27); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero (FStar.Fin.in_ @u2 @x4 @x5)))
      (let ((@lb7 @x1))
       (ite
        (is-FStar.Pervasives.Native.None @lb7)
        ;; def=FStar.Fin.fsti(65,26-65,95); use=FStar.Fin.fst(36,8-36,12)
        (forall ((@x8 Term))
         (! (implies
           (HasType @x8 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5))
           ;; def=FStar.Fin.fsti(65,70-65,94); use=FStar.Fin.fst(36,8-36,12)
           (= (ApplyTT @x6 (FStar.Seq.Base.index @u2 @x4 @x5 @x8)) (BoxBool false)))
          :qid refinement_interpretation_Tm_refine_7fc55e440e238a7ffb444db13e751091.1))
        (ite
         (is-FStar.Pervasives.Native.Some @lb7)
         ;; def=FStar.Fin.fsti(66,28-66,53); use=FStar.Fin.fst(36,8-36,12)
         (and
          ;; def=FStar.Fin.fsti(66,28-66,34); use=FStar.Fin.fst(36,8-36,12)
          (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Pervasives.Native.Some_@v @lb7)))
          ;; def=FStar.Fin.fsti(66,38-66,53); use=FStar.Fin.fst(36,8-36,12)
          (BoxBool_proj_0
           (ApplyTT @x6 (FStar.Seq.Base.index @u2 @x4 @x5 (FStar.Pervasives.Native.Some_@v @lb7)))))
         Unreachable)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7fc55e440e238a7ffb444db13e751091))
  :named refinement_interpretation_Tm_refine_7fc55e440e238a7ffb444db13e751091))
; haseq for Tm_refine_7fc55e440e238a7ffb444db13e751091
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(62,11-62,27); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.Pervasives.Native.option U_zero (FStar.Fin.in_ @u0 @x2 @x3)))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7fc55e440e238a7ffb444db13e751091))
  :named haseqTm_refine_7fc55e440e238a7ffb444db13e751091))
; s: S.seq a -> p: (_: a -> bool) -> i: under (S.length s) {S.length s - i << S.length s - i}   -> Pure (option (in_ s))
(declare-fun Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 (Universe) Term)
; kinding_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80))
  :named kinding_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 @u2)))
    :qid FStar.Fin_pre_typing_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80))
  :named FStar.Fin_pre_typing_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80))
; interpretation_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 @u1))
     (and
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Seq.Base.seq @u1 @x2))
          (HasType @x4 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
          (HasType @x5 (Tm_refine_58f42b8de11224e0de423035b29f7783 @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u1 @x5 @x2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Fin_interpretation_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80.1))
      (IsTotFun @x0)
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Fin_interpretation_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80.2))
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80.3))
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Seq.Base.seq @u1 @x2))
          (HasType @x4 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Fin_interpretation_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 @u1)))
    :qid FStar.Fin_interpretation_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80))
  :named FStar.Fin_interpretation_Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80))
(declare-fun FStar.Fin.find@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Fin.find@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.Fin.find @u0 @x1 @x2 @x3 @x4))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Fin.find@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.Fin.find @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Fin.find.1))
    :pattern ((FStar.Fin.find@tok @u0))
    :qid token_correspondence_FStar.Fin.find))
  :named token_correspondence_FStar.Fin.find))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Fin.find@tok @u0) (Tm_arrow_23f4d00a4fa54fdba50a212df6c4ef80 @u0))
    :pattern ((FStar.Fin.find@tok @u0))
    :qid function_token_typing_FStar.Fin.find))
  :named function_token_typing_FStar.Fin.find))


; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x4 (Tm_refine_58f42b8de11224e0de423035b29f7783 @u0 @x1 @x2)))
     (HasType
      (FStar.Fin.find @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x4 @x1 @x2 @x3)))
    :pattern ((FStar.Fin.find @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Fin.find))
  :named typing_FStar.Fin.find))
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_c2af4b235db9a4cc200a201916fa48db (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,12-40,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_c2af4b235db9a4cc200a201916fa48db @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c2af4b235db9a4cc200a201916fa48db @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c2af4b235db9a4cc200a201916fa48db))
  :named refinement_kinding_Tm_refine_c2af4b235db9a4cc200a201916fa48db))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,12-40,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c2af4b235db9a4cc200a201916fa48db @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Fin.under
        (FStar.Seq.Base.length
         @u2
         x_c3bb949bb239f2ce5b3ef70d53003747_1
         x_c0787aacee102fecb89011df40ba9bec_2)))
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,12-40,16)
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,12-40,16)
      (Valid
       ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,12-40,16)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Subtraction
         (FStar.Seq.Base.length
          @u2
          x_c3bb949bb239f2ce5b3ef70d53003747_1
          x_c0787aacee102fecb89011df40ba9bec_2)
         @x1)
        (Prims.op_Subtraction
         (FStar.Seq.Base.length
          @u2
          x_c3bb949bb239f2ce5b3ef70d53003747_1
          x_c0787aacee102fecb89011df40ba9bec_2)
         x_a4dc5377c11e51df5f875186a5915edf_4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c2af4b235db9a4cc200a201916fa48db @u2)))
    :qid refinement_interpretation_Tm_refine_c2af4b235db9a4cc200a201916fa48db))
  :named refinement_interpretation_Tm_refine_c2af4b235db9a4cc200a201916fa48db))
; haseq for Tm_refine_c2af4b235db9a4cc200a201916fa48db
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,12-40,16)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c2af4b235db9a4cc200a201916fa48db @u0)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.Fin.under
        (FStar.Seq.Base.length
         @u0
         x_c3bb949bb239f2ce5b3ef70d53003747_1
         x_c0787aacee102fecb89011df40ba9bec_2)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c2af4b235db9a4cc200a201916fa48db @u0))))
    :qid haseqTm_refine_c2af4b235db9a4cc200a201916fa48db))
  :named haseqTm_refine_c2af4b235db9a4cc200a201916fa48db))
(declare-fun Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(65,34-65,68); use=FStar.Fin.fst(40,12-40,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b))
  :named refinement_kinding_Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(65,34-65,68); use=FStar.Fin.fst(40,12-40,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Fin.fsti(65,42-65,48); use=FStar.Fin.fst(40,12-40,16)
      (<=
       (BoxInt_proj_0 (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1)))
       (BoxInt_proj_0 @x1))
      ;; def=FStar.Fin.fsti(65,52-65,66); use=FStar.Fin.fst(40,12-40,16)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         @u2
         x_c3bb949bb239f2ce5b3ef70d53003747_1
         x_c0787aacee102fecb89011df40ba9bec_2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b @u2)))
    :qid refinement_interpretation_Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b))
  :named refinement_interpretation_Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b))
; haseq for Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(65,34-65,68); use=FStar.Fin.fst(40,12-40,16)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b @u0))))
    :qid haseqTm_refine_5a4fc25b2da9fd1ea95621a7b81d515b))
  :named haseqTm_refine_5a4fc25b2da9fd1ea95621a7b81d515b))
(declare-fun Tm_refine_48d7ac87733b1871e72d47b748f75b89 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(65,34-65,68); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_48d7ac87733b1871e72d47b748f75b89 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48d7ac87733b1871e72d47b748f75b89 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48d7ac87733b1871e72d47b748f75b89))
  :named refinement_kinding_Tm_refine_48d7ac87733b1871e72d47b748f75b89))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(65,34-65,68); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48d7ac87733b1871e72d47b748f75b89 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Fin.fsti(65,42-65,48); use=FStar.Fin.fst(37,2-41,16)
      (<= (BoxInt_proj_0 x_a4dc5377c11e51df5f875186a5915edf_4) (BoxInt_proj_0 @x1))
      ;; def=FStar.Fin.fsti(65,52-65,66); use=FStar.Fin.fst(37,2-41,16)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         @u2
         x_c3bb949bb239f2ce5b3ef70d53003747_1
         x_c0787aacee102fecb89011df40ba9bec_2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_48d7ac87733b1871e72d47b748f75b89 @u2)))
    :qid refinement_interpretation_Tm_refine_48d7ac87733b1871e72d47b748f75b89))
  :named refinement_interpretation_Tm_refine_48d7ac87733b1871e72d47b748f75b89))
; haseq for Tm_refine_48d7ac87733b1871e72d47b748f75b89
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(65,34-65,68); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_48d7ac87733b1871e72d47b748f75b89 @u0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_48d7ac87733b1871e72d47b748f75b89 @u0))))
    :qid haseqTm_refine_48d7ac87733b1871e72d47b748f75b89))
  :named haseqTm_refine_48d7ac87733b1871e72d47b748f75b89))
; Encoding query formula : forall (p: Prims.pure_post (FStar.Pervasives.Native.option (FStar.Fin.in_ s))).
;   (forall (pure_result: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;       (match pure_result with
;         | FStar.Pervasives.Native.None  ->
;           forall (k: Prims.nat{i <= k /\ k < FStar.Seq.Base.length s}).
;             p (FStar.Seq.Base.index s k) == false
;         | FStar.Pervasives.Native.Some j -> i <= j /\ p (FStar.Seq.Base.index s j)) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post (FStar.Pervasives.Native.option (FStar.Fin.in_ s))).
;       (forall (x: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;           {:pattern Prims.guard_free (k x)}
;           (x ==
;             (match p (FStar.Seq.Base.index s i) with
;               | true -> FStar.Pervasives.Native.Some i
;               | _ ->
;                 (match i + 1 < FStar.Seq.Base.length s with
;                   | true -> FStar.Fin.find s p (i + 1)
;                   | _ -> FStar.Pervasives.Native.None)
;                 <:
;                 FStar.Pervasives.Native.option (FStar.Fin.in_ s)) ==>
;             (forall (return_val: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;                 return_val == x ==> p return_val)) ==>
;           k x) ==>
;       (p (FStar.Seq.Base.index s i) == true ==>
;         (forall (any_result: FStar.Pervasives.Native.option (FStar.Fin.in_ s)). k any_result)) /\
;       (~(p (FStar.Seq.Base.index s i) = true) ==>
;         (forall (b: Prims.bool).
;             p (FStar.Seq.Base.index s i) == b ==>
;             (forall (k: Prims.pure_post (FStar.Pervasives.Native.option (FStar.Fin.in_ s))).
;                 (forall (x: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;                     {:pattern Prims.guard_free (k x)}
;                     k x ==> k x) ==>
;                 (i + 1 < FStar.Seq.Base.length s == true ==>
;                   i + 1 >= 0 /\ i + 1 < FStar.Seq.Base.length s /\
;                   FStar.Seq.Base.length s - (i + 1) << FStar.Seq.Base.length s - i /\
;                   (forall (return_val:
;                       i:
;                       FStar.Fin.under (FStar.Seq.Base.length s)
;                         {FStar.Seq.Base.length s - i << FStar.Seq.Base.length s - i}).
;                       return_val == i + 1 ==>
;                       (forall (pure_result: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;                           (match pure_result with
;                             | FStar.Pervasives.Native.None  ->
;                               forall (k: Prims.nat{i + 1 <= k /\ k < FStar.Seq.Base.length s}).
;                                 p (FStar.Seq.Base.index s k) == false
;                             | FStar.Pervasives.Native.Some j ->
;                               i + 1 <= j /\ p (FStar.Seq.Base.index s j)) ==>
;                           k pure_result))) /\
;                 (~(i + 1 < FStar.Seq.Base.length s = true) ==>
;                   (forall (b: Prims.bool).
;                       i + 1 < FStar.Seq.Base.length s == b ==>
;                       (forall (any_result: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;                           k any_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec find’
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
   ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         U_zero
         (FStar.Pervasives.Native.option
          U_zero
          (FStar.Fin.in_
           uu___440
           x_c3bb949bb239f2ce5b3ef70d53003747_1
           x_c0787aacee102fecb89011df40ba9bec_2))))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(37,2-41,16)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or
            label_1
            (HasType
             @x1
             (FStar.Pervasives.Native.option
              U_zero
              (FStar.Fin.in_
               uu___440
               x_c3bb949bb239f2ce5b3ef70d53003747_1
               x_c0787aacee102fecb89011df40ba9bec_2))))
           (let ((@lb2 @x1))
            (ite
             (is-FStar.Pervasives.Native.None @lb2)
             ;; def=FStar.Fin.fsti(65,26-65,95); use=FStar.Fin.fst(37,2-41,16)
             (forall ((@x3 Term))
              (! (implies
                (HasType @x3 (Tm_refine_48d7ac87733b1871e72d47b748f75b89 uu___440))
                ;; def=FStar.Fin.fsti(65,70-65,94); use=FStar.Fin.fst(37,2-41,16)
                (or
                 label_2
                 ;; def=FStar.Fin.fsti(65,70-65,94); use=FStar.Fin.fst(37,2-41,16)
                 (=
                  (ApplyTT
                   x_1f832c318e8f0fcdead14c22db407dd7_3
                   (FStar.Seq.Base.index
                    uu___440
                    x_c3bb949bb239f2ce5b3ef70d53003747_1
                    x_c0787aacee102fecb89011df40ba9bec_2
                    @x3))
                  (BoxBool false))))
               :qid @query.2))
             (ite
              (is-FStar.Pervasives.Native.Some @lb2)
              ;; def=FStar.Fin.fsti(66,28-66,53); use=FStar.Fin.fst(37,2-41,16)
              (and
               ;; def=FStar.Fin.fsti(66,28-66,34); use=FStar.Fin.fst(37,2-41,16)
               (or
                label_3
                ;; def=FStar.Fin.fsti(66,28-66,34); use=FStar.Fin.fst(37,2-41,16)
                (<=
                 (BoxInt_proj_0 x_a4dc5377c11e51df5f875186a5915edf_4)
                 (BoxInt_proj_0 (FStar.Pervasives.Native.Some_@v @lb2))))
               ;; def=FStar.Fin.fsti(66,38-66,53); use=FStar.Fin.fst(37,2-41,16)
               (or
                label_4
                ;; def=FStar.Fin.fsti(66,38-66,53); use=FStar.Fin.fst(37,2-41,16)
                (BoxBool_proj_0
                 (ApplyTT
                  x_1f832c318e8f0fcdead14c22db407dd7_3
                  (FStar.Seq.Base.index
                   uu___440
                   x_c3bb949bb239f2ce5b3ef70d53003747_1
                   x_c0787aacee102fecb89011df40ba9bec_2
                   (FStar.Pervasives.Native.Some_@v @lb2))))))
              Unreachable))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(37,2-41,16)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(37,2-41,16)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(37,2-41,16)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(37,2-41,16)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(37,2-41,16)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType
           @x1
           (Prims.pure_post
            U_zero
            (FStar.Pervasives.Native.option
             U_zero
             (FStar.Fin.in_
              uu___440
              x_c3bb949bb239f2ce5b3ef70d53003747_1
              x_c0787aacee102fecb89011df40ba9bec_2))))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(37,2-41,16)
          (forall ((@x2 Term))
           (! (implies
             (implies
              ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
              (=
               @x2
               (let
                 ((@lb3
                   (ApplyTT
                    x_1f832c318e8f0fcdead14c22db407dd7_3
                    (FStar.Seq.Base.index
                     uu___440
                     x_c3bb949bb239f2ce5b3ef70d53003747_1
                     x_c0787aacee102fecb89011df40ba9bec_2
                     x_a4dc5377c11e51df5f875186a5915edf_4))))
                (ite
                 (= @lb3 (BoxBool true))
                 (FStar.Pervasives.Native.Some
                  U_zero
                  (FStar.Fin.in_
                   uu___440
                   x_c3bb949bb239f2ce5b3ef70d53003747_1
                   x_c0787aacee102fecb89011df40ba9bec_2)
                  x_a4dc5377c11e51df5f875186a5915edf_4)
                 (let
                   ((@lb4
                     (Prims.op_LessThan
                      (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1))
                      (FStar.Seq.Base.length
                       uu___440
                       x_c3bb949bb239f2ce5b3ef70d53003747_1
                       x_c0787aacee102fecb89011df40ba9bec_2))))
                  (ite
                   (= @lb4 (BoxBool true))
                   (FStar.Fin.find
                    uu___440
                    x_c3bb949bb239f2ce5b3ef70d53003747_1
                    x_c0787aacee102fecb89011df40ba9bec_2
                    x_1f832c318e8f0fcdead14c22db407dd7_3
                    (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1)))
                   (FStar.Pervasives.Native.None
                    U_zero
                    (FStar.Fin.in_
                     uu___440
                     x_c3bb949bb239f2ce5b3ef70d53003747_1
                     x_c0787aacee102fecb89011df40ba9bec_2)))))))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (FStar.Pervasives.Native.option
                    U_zero
                    (FStar.Fin.in_
                     uu___440
                     x_c3bb949bb239f2ce5b3ef70d53003747_1
                     x_c0787aacee102fecb89011df40ba9bec_2)))
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x0 @x3)))
                :qid @query.5)))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(37,2-41,16)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(37,2-41,16)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(37,2-41,16)
         (and
          (implies
           ;; def=FStar.Fin.fst(37,5-37,20); use=FStar.Fin.fst(37,5-37,20)
           (=
            (ApplyTT
             x_1f832c318e8f0fcdead14c22db407dd7_3
             (FStar.Seq.Base.index
              uu___440
              x_c3bb949bb239f2ce5b3ef70d53003747_1
              x_c0787aacee102fecb89011df40ba9bec_2
              x_a4dc5377c11e51df5f875186a5915edf_4))
            (BoxBool true))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(37,2-41,16)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (FStar.Pervasives.Native.option
                U_zero
                (FStar.Fin.in_
                 uu___440
                 x_c3bb949bb239f2ce5b3ef70d53003747_1
                 x_c0787aacee102fecb89011df40ba9bec_2)))
              ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(37,2-41,16)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(37,2-41,16)
               (ApplyTT @x1 @x2)))
             :qid @query.6)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(37,2-41,16)
           (not
            ;; def=FStar.Fin.fst(37,5-37,20); use=FStar.Fin.fst(37,5-37,20)
            (=
             (ApplyTT
              x_1f832c318e8f0fcdead14c22db407dd7_3
              (FStar.Seq.Base.index
               uu___440
               x_c3bb949bb239f2ce5b3ef70d53003747_1
               x_c0787aacee102fecb89011df40ba9bec_2
               x_a4dc5377c11e51df5f875186a5915edf_4))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(37,2-41,16)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Fin.fst(37,5-41,16); use=FStar.Fin.fst(37,5-41,16)
               (=
                (ApplyTT
                 x_1f832c318e8f0fcdead14c22db407dd7_3
                 (FStar.Seq.Base.index
                  uu___440
                  x_c3bb949bb239f2ce5b3ef70d53003747_1
                  x_c0787aacee102fecb89011df40ba9bec_2
                  x_a4dc5377c11e51df5f875186a5915edf_4))
                @x2))
              ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(37,2-41,16)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Prims.pure_post
                    U_zero
                    (FStar.Pervasives.Native.option
                     U_zero
                     (FStar.Fin.in_
                      uu___440
                      x_c3bb949bb239f2ce5b3ef70d53003747_1
                      x_c0787aacee102fecb89011df40ba9bec_2))))
                  ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(37,2-41,16)
                  (forall ((@x4 Term))
                   (! (implies
                     ;; def=Prims.fst(368,75-368,81); use=FStar.Fin.fst(37,2-41,16)
                     (Valid
                      ;; def=Prims.fst(368,75-368,81); use=FStar.Fin.fst(37,2-41,16)
                      (ApplyTT @x1 @x4))
                     ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(37,2-41,16)
                     (Valid
                      ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(37,2-41,16)
                      (ApplyTT @x3 @x4)))
                    :weight 0
                    :pattern ((ApplyTT @x3 @x4))
                    :qid @query.9)))
                 ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(37,2-41,16)
                 (and
                  (implies
                   ;; def=FStar.Fin.fst(39,10-39,28); use=FStar.Fin.fst(39,10-39,28)
                   (=
                    (Prims.op_LessThan
                     (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1))
                     (FStar.Seq.Base.length
                      uu___440
                      x_c3bb949bb239f2ce5b3ef70d53003747_1
                      x_c0787aacee102fecb89011df40ba9bec_2))
                    (BoxBool true))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(37,2-41,16)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(40,24-40,31)
                    (or
                     label_5
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(40,24-40,31)
                     (>=
                      (BoxInt_proj_0
                       (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1)))
                      (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(40,24-40,31)
                    (or
                     label_6
                     ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(40,24-40,31)
                     (<
                      (BoxInt_proj_0
                       (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1)))
                      (BoxInt_proj_0
                       (FStar.Seq.Base.length
                        uu___440
                        x_c3bb949bb239f2ce5b3ef70d53003747_1
                        x_c0787aacee102fecb89011df40ba9bec_2))))
                    ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,24-40,31)
                    (or
                     label_7
                     ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,24-40,31)
                     (Valid
                      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(40,24-40,31)
                      (Prims.precedes
                       U_zero
                       U_zero
                       Prims.int
                       Prims.int
                       (Prims.op_Subtraction
                        (FStar.Seq.Base.length
                         uu___440
                         x_c3bb949bb239f2ce5b3ef70d53003747_1
                         x_c0787aacee102fecb89011df40ba9bec_2)
                        (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1)))
                       (Prims.op_Subtraction
                        (FStar.Seq.Base.length
                         uu___440
                         x_c3bb949bb239f2ce5b3ef70d53003747_1
                         x_c0787aacee102fecb89011df40ba9bec_2)
                        x_a4dc5377c11e51df5f875186a5915edf_4))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(37,2-41,16)
                    (forall ((@x4 Term))
                     (! (implies
                       (and
                        (HasType @x4 (Tm_refine_c2af4b235db9a4cc200a201916fa48db uu___440))
                        ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(37,2-41,16)
                        (= @x4 (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1))))
                       ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(40,12-40,16)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType
                            @x5
                            (FStar.Pervasives.Native.option
                             U_zero
                             (FStar.Fin.in_
                              uu___440
                              x_c3bb949bb239f2ce5b3ef70d53003747_1
                              x_c0787aacee102fecb89011df40ba9bec_2)))
                           (let ((@lb6 @x5))
                            (ite
                             (is-FStar.Pervasives.Native.None @lb6)
                             ;; def=FStar.Fin.fsti(65,26-65,95); use=FStar.Fin.fst(40,12-40,16)
                             (forall ((@x7 Term))
                              (! (implies
                                (HasType @x7 (Tm_refine_5a4fc25b2da9fd1ea95621a7b81d515b uu___440))
                                ;; def=FStar.Fin.fsti(65,70-65,94); use=FStar.Fin.fst(40,12-40,16)
                                (=
                                 (ApplyTT
                                  x_1f832c318e8f0fcdead14c22db407dd7_3
                                  (FStar.Seq.Base.index
                                   uu___440
                                   x_c3bb949bb239f2ce5b3ef70d53003747_1
                                   x_c0787aacee102fecb89011df40ba9bec_2
                                   @x7))
                                 (BoxBool false)))
                               :qid @query.12))
                             (ite
                              (is-FStar.Pervasives.Native.Some @lb6)
                              ;; def=FStar.Fin.fsti(66,28-66,53); use=FStar.Fin.fst(40,12-40,16)
                              (and
                               ;; def=FStar.Fin.fsti(66,28-66,34); use=FStar.Fin.fst(40,12-40,16)
                               (<=
                                (BoxInt_proj_0
                                 (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1)))
                                (BoxInt_proj_0 (FStar.Pervasives.Native.Some_@v @lb6)))
                               ;; def=FStar.Fin.fsti(66,38-66,53); use=FStar.Fin.fst(40,12-40,16)
                               (BoxBool_proj_0
                                (ApplyTT
                                 x_1f832c318e8f0fcdead14c22db407dd7_3
                                 (FStar.Seq.Base.index
                                  uu___440
                                  x_c3bb949bb239f2ce5b3ef70d53003747_1
                                  x_c0787aacee102fecb89011df40ba9bec_2
                                  (FStar.Pervasives.Native.Some_@v @lb6)))))
                              Unreachable))))
                          ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(40,12-40,16)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(40,12-40,16)
                           (ApplyTT @x3 @x5)))
                         :qid @query.11)))
                      :qid @query.10))))
                  (implies
                   ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(37,2-41,16)
                   (not
                    ;; def=FStar.Fin.fst(39,10-39,28); use=FStar.Fin.fst(39,10-39,28)
                    (=
                     (Prims.op_LessThan
                      (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1))
                      (FStar.Seq.Base.length
                       uu___440
                       x_c3bb949bb239f2ce5b3ef70d53003747_1
                       x_c0787aacee102fecb89011df40ba9bec_2))
                     (BoxBool true)))
                   ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(37,2-41,16)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 Prims.bool)
                       ;; def=FStar.Fin.fst(39,10-41,16); use=FStar.Fin.fst(39,10-41,16)
                       (=
                        (Prims.op_LessThan
                         (Prims.op_Addition x_a4dc5377c11e51df5f875186a5915edf_4 (BoxInt 1))
                         (FStar.Seq.Base.length
                          uu___440
                          x_c3bb949bb239f2ce5b3ef70d53003747_1
                          x_c0787aacee102fecb89011df40ba9bec_2))
                        @x4))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(37,2-41,16)
                      (forall ((@x5 Term))
                       (! (implies
                         (HasType
                          @x5
                          (FStar.Pervasives.Native.option
                           U_zero
                           (FStar.Fin.in_
                            uu___440
                            x_c3bb949bb239f2ce5b3ef70d53003747_1
                            x_c0787aacee102fecb89011df40ba9bec_2)))
                         ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(37,2-41,16)
                         (Valid
                          ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(37,2-41,16)
                          (ApplyTT @x3 @x5)))
                        :qid @query.14)))
                     :qid @query.13)))))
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

; QUERY ID: (FStar.Fin.find, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___440 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_refine_244f439644db4159e9c7a8716dff9917 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_244f439644db4159e9c7a8716dff9917 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_244f439644db4159e9c7a8716dff9917 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_244f439644db4159e9c7a8716dff9917))
  :named refinement_kinding_Tm_refine_244f439644db4159e9c7a8716dff9917))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_244f439644db4159e9c7a8716dff9917 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Fin.under (FStar.Seq.Base.length @u2 @x3 @x4)))
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      (Valid
       ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
       (Prims.precedes
        U_zero
        U_zero
        Prims.int
        Prims.int
        (Prims.op_Subtraction (FStar.Seq.Base.length @u2 @x3 @x4) @x1)
        (Prims.op_Subtraction (FStar.Seq.Base.length @u2 @x5 @x6) @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_244f439644db4159e9c7a8716dff9917 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_244f439644db4159e9c7a8716dff9917))
  :named refinement_interpretation_Tm_refine_244f439644db4159e9c7a8716dff9917))
; haseq for Tm_refine_244f439644db4159e9c7a8716dff9917
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_244f439644db4159e9c7a8716dff9917 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_244f439644db4159e9c7a8716dff9917 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_244f439644db4159e9c7a8716dff9917))
  :named haseqTm_refine_244f439644db4159e9c7a8716dff9917))

; Encoding query formula : forall (a: Type)
;   (s: FStar.Seq.Base.seq a)
;   (p: (_: a -> Prims.bool))
;   (i: FStar.Fin.under (FStar.Seq.Base.length s))
;   (a: Type)
;   (s: FStar.Seq.Base.seq a)
;   (p: (_: a -> Prims.bool))
;   (i:
;   FStar.Fin.under (FStar.Seq.Base.length s)
;     {FStar.Seq.Base.length s - i << FStar.Seq.Base.length s - i})
;   (_: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Prims.prop).
;     (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(None? _) /\ ~(Some? _) ==> Prims.l_False) /\
;     (_ == FStar.Pervasives.Native.None ==>
;       (forall (k: Prims.nat{i <= k /\ k < FStar.Seq.Base.length s}).
;           (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length s}\n    got type k: Prims.nat{i <= k /\ k < FStar.Seq.Base.length s} *)
;           i <= k /\ k < FStar.Seq.Base.length s ==> k < FStar.Seq.Base.length s))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec find’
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
   ;; def=FStar.Fin.fst(36,0-41,16); use=FStar.Fin.fst(36,0-41,16)
   (forall
     ((@x0 Term)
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
       (HasType @x0 (Tm_type uu___440))
       (HasType @x1 (FStar.Seq.Base.seq uu___440 @x0))
       (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 uu___440))
       (HasType @x3 (FStar.Fin.under (FStar.Seq.Base.length uu___440 @x0 @x1)))
       (HasType @x4 (Tm_type uu___440))
       (HasType @x5 (FStar.Seq.Base.seq uu___440 @x4))
       (HasType @x6 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x4 uu___440))
       (HasType @x7 (Tm_refine_244f439644db4159e9c7a8716dff9917 uu___440 @x4 @x5 @x0 @x1 @x3))
       (HasType @x8 (FStar.Pervasives.Native.option U_zero (FStar.Fin.in_ uu___440 @x4 @x5))))
      ;; def=FStar.Fin.fst(37,2-41,16); use=FStar.Fin.fst(37,2-41,16)
      (forall ((@x9 Term))
       (! (implies
         (and
          (HasType @x9 (Prims.pure_post U_zero Prims.prop))
          ;; def=Prims.fst(368,29-368,90); use=FStar.Fin.fst(37,2-41,16)
          (forall ((@x10 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(37,2-41,16)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(37,2-41,16)
             (ApplyTT @x9 @x10))
            :pattern ((ApplyTT @x9 @x10))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(37,2-41,16)
         (and
          (implies
           ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fst(37,2-41,16)
           (and
            ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fst(37,2-41,16)
            (not
             ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fst(37,2-41,16)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_None U_zero (FStar.Fin.in_ uu___440 @x4 @x5) @x8)))
            ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fst(37,2-41,16)
            (not
             ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fst(37,2-41,16)
             (BoxBool_proj_0
              (FStar.Pervasives.Native.uu___is_Some U_zero (FStar.Fin.in_ uu___440 @x4 @x5) @x8))))
           label_1)
          (implies
           ;; def=FStar.Fin.fsti(64,16-66,53); use=FStar.Fin.fst(37,2-41,16)
           (= @x8 (FStar.Pervasives.Native.None U_zero (FStar.Fin.in_ uu___440 @x4 @x5)))
           ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(37,2-41,16)
           (forall ((@x10 Term))
            (! (implies
              (and
               (HasType @x10 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc uu___440 @x7 @x4 @x5))
               ;; def=FStar.Fin.fsti(65,42-65,48); use=FStar.Fin.fst(37,2-41,16)
               (<= (BoxInt_proj_0 @x7) (BoxInt_proj_0 @x10))
               ;; def=FStar.Fin.fsti(65,52-65,66); use=FStar.Fin.fst(37,2-41,16)
               (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 (FStar.Seq.Base.length uu___440 @x4 @x5))))
              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fsti(65,83-65,84)
              (or
               label_2
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(37,2-41,16)
               (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 (FStar.Seq.Base.length uu___440 @x4 @x5)))))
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

; QUERY ID: (FStar.Fin.find, 3)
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_1f84271f661534a00a661a9c60dfa805 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Fin.fsti(72,20-73,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1) (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1) (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_1f84271f661534a00a661a9c60dfa805))
  :named refinement_kinding_Tm_refine_1f84271f661534a00a661a9c60dfa805))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Fin.fsti(72,20-73,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)))
      ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fsti(73,6-73,10)
      (>
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.Fin.under @x2) @x3))
       (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1f84271f661534a00a661a9c60dfa805))
  :named refinement_interpretation_Tm_refine_1f84271f661534a00a661a9c60dfa805))
; haseq for Tm_refine_1f84271f661534a00a661a9c60dfa805
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Fin.fsti(72,20-73,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1))))
    :qid haseqTm_refine_1f84271f661534a00a661a9c60dfa805))
  :named haseqTm_refine_1f84271f661534a00a661a9c60dfa805))
; Encoding query formula : forall (n: Prims.nat)
;   (s: FStar.Seq.Base.seq (FStar.Fin.under n))
;   (_: _: (FStar.Fin.in_ s & FStar.Fin.in_ s){FStar.Seq.Base.length s > n}).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.Fin.in_ s) (b: FStar.Fin.in_ s).
;     _ == (b, b) ==> b < b ==> Prims.hasEq (FStar.Fin.under n)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Fin.pigeonhole’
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
   ;; def=FStar.Fin.fsti(72,0-76,19); use=FStar.Fin.fsti(72,0-76,19)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x0)))
       (HasType @x2 (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fsti(72,20-73,26)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fsti(72,20-73,26)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1))
             ;; def=FStar.Fin.fsti(75,21-75,27); use=FStar.Fin.fsti(72,20-73,26)
             (=
              @x2
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)
               (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)
               @x3
               @x4))
             ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fsti(72,20-73,26)
             (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x4)))
            ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fsti(75,43-75,50)
            (or
             label_1
             ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fsti(72,20-73,26)
             (Valid
              ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fsti(72,20-73,26)
              (Prims.hasEq U_zero (FStar.Fin.under @x0)))))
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

; QUERY ID: (FStar.Fin.pigeonhole, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.find (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Fin.find.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Base.init (Universe Term Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.unit () Term)
; i: Prims.nat{i < len} -> a
(declare-fun Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 (Term Term Universe) Term)
(declare-fun Tm_refine_7fc55e440e238a7ffb444db13e751091 (Universe Term Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Fin.find @u0 @x1 @x2 @x3 @x4)
     (FStar.Fin.find.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Fin.find @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_FStar.Fin.find.fuel_instrumented))
  :named @fuel_correspondence_FStar.Fin.find.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Fin.find.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (FStar.Fin.find.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.Fin.find.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_FStar.Fin.find.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Fin.find.fuel_instrumented))
; interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x1 @x2 @u3))
     (and
      ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Base_interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x1 @x2 @u3)))
    :qid FStar.Seq.Base_interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
  :named FStar.Seq.Base_interpretation_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for fuel-instrumented recursive function: FStar.Fin.find
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Seq.Base.seq @u1 @x2))
      (HasType @x4 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x5 (FStar.Fin.under (FStar.Seq.Base.length @u1 @x2 @x3))))
     (=
      (FStar.Fin.find.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let ((@lb6 (ApplyTT @x4 (FStar.Seq.Base.index @u1 @x2 @x3 @x5))))
       (ite
        (= @lb6 (BoxBool true))
        (FStar.Pervasives.Native.Some U_zero (FStar.Fin.in_ @u1 @x2 @x3) @x5)
        (let
          ((@lb7
            (Prims.op_LessThan
             (Prims.op_Addition @x5 (BoxInt 1))
             (FStar.Seq.Base.length @u1 @x2 @x3))))
         (ite
          (= @lb7 (BoxBool true))
          (FStar.Fin.find.fuel_instrumented @u0 @u1 @x2 @x3 @x4 (Prims.op_Addition @x5 (BoxInt 1)))
          (FStar.Pervasives.Native.None U_zero (FStar.Fin.in_ @u1 @x2 @x3))))))))
    :weight 0
    :pattern ((FStar.Fin.find.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_FStar.Fin.find.fuel_instrumented))
  :named equation_with_fuel_FStar.Fin.find.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_7fc55e440e238a7ffb444db13e751091
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(62,11-62,27); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.Pervasives.Native.option U_zero (FStar.Fin.in_ @u0 @x2 @x3)))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7fc55e440e238a7ffb444db13e751091))
  :named haseqTm_refine_7fc55e440e238a7ffb444db13e751091))
; kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
  :named kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
; Lemma: FStar.Seq.Base.init_index_
;;; Fact-ids: Name FStar.Seq.Base.init_index_; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x2 @x1 @u0))
      (HasType @x4 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(218,20-218,27); use=FStar.Seq.Base.fsti(218,20-218,27)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x2)))
     ;; def=FStar.Seq.Base.fsti(219,13-219,56); use=FStar.Seq.Base.fsti(219,13-219,56)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3) @x4) (ApplyTT @x3 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.init_index_))
  :named lemma_FStar.Seq.Base.init_index_))
; Lemma: FStar.Seq.Base.lemma_init_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_init_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x2 @x1 @u0)))
     ;; def=FStar.Seq.Base.fsti(99,11-99,41); use=FStar.Seq.Base.fsti(99,11-99,41)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.init @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_init_len))
  :named lemma_FStar.Seq.Base.lemma_init_len))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; refinement_interpretation
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(62,11-62,27); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero (FStar.Fin.in_ @u2 @x4 @x5)))
      (let ((@lb7 @x1))
       (ite
        (is-FStar.Pervasives.Native.None @lb7)
        ;; def=FStar.Fin.fsti(65,26-65,95); use=FStar.Fin.fst(36,8-36,12)
        (forall ((@x8 Term))
         (! (implies
           (HasType @x8 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u2 @x3 @x4 @x5))
           ;; def=FStar.Fin.fsti(65,70-65,94); use=FStar.Fin.fst(36,8-36,12)
           (= (ApplyTT @x6 (FStar.Seq.Base.index @u2 @x4 @x5 @x8)) (BoxBool false)))
          :qid refinement_interpretation_Tm_refine_7fc55e440e238a7ffb444db13e751091.1))
        (ite
         (is-FStar.Pervasives.Native.Some @lb7)
         ;; def=FStar.Fin.fsti(66,28-66,53); use=FStar.Fin.fst(36,8-36,12)
         (and
          ;; def=FStar.Fin.fsti(66,28-66,34); use=FStar.Fin.fst(36,8-36,12)
          (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Pervasives.Native.Some_@v @lb7)))
          ;; def=FStar.Fin.fsti(66,38-66,53); use=FStar.Fin.fst(36,8-36,12)
          (BoxBool_proj_0
           (ApplyTT @x6 (FStar.Seq.Base.index @u2 @x4 @x5 (FStar.Pervasives.Native.Some_@v @lb7)))))
         Unreachable)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7fc55e440e238a7ffb444db13e751091))
  :named refinement_interpretation_Tm_refine_7fc55e440e238a7ffb444db13e751091))
; refinement kinding
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(62,11-62,27); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7fc55e440e238a7ffb444db13e751091))
  :named refinement_kinding_Tm_refine_7fc55e440e238a7ffb444db13e751091))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Seq.Base.seq @u1 @x2))
      (HasType @x4 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x5 (FStar.Fin.under (FStar.Seq.Base.length @u1 @x2 @x3))))
     (HasType
      (FStar.Fin.find.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u1 @x5 @x2 @x3 @x4)))
    :pattern ((FStar.Fin.find.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Fin.find.fuel_instrumented))
  :named token_correspondence_FStar.Fin.find.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Fin.find; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(36,8-36,12); use=FStar.Fin.fst(36,8-36,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x4 (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2))))
     (HasType
      (FStar.Fin.find @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_7fc55e440e238a7ffb444db13e751091 @u0 @x4 @x1 @x2 @x3)))
    :pattern ((FStar.Fin.find @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Fin.find))
  :named typing_FStar.Fin.find))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.init; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,26-39,30); use=FStar.Seq.Base.fsti(39,26-39,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x2 @x1 @u0)))
     (HasType (FStar.Seq.Base.init @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.init @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.init))
  :named typing_FStar.Seq.Base.init))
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
(push) ;; push{1
; n : Prims.nat (Prims.nat)
(declare-fun x_bb4e1c9af0265270f8e7a5f250f730e2_0 () Term)
; binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0
;;; Fact-ids: 
(assert
 (! (HasType x_bb4e1c9af0265270f8e7a5f250f730e2_0 Prims.nat)
  :named binder_x_bb4e1c9af0265270f8e7a5f250f730e2_0))
; s : FStar.Seq.Base.seq (FStar.Fin.under n) (FStar.Seq.Base.seq (FStar.Fin.under n))
(declare-fun x_5d5fd0f2e904fba78f4deddbfe99dd25_1 () Term)
; binder_x_5d5fd0f2e904fba78f4deddbfe99dd25_1
;;; Fact-ids: 
(assert
 (! (HasType
   x_5d5fd0f2e904fba78f4deddbfe99dd25_1
   (FStar.Seq.Base.seq U_zero (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
  :named binder_x_5d5fd0f2e904fba78f4deddbfe99dd25_1))
(declare-fun Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_04d1f89a4d6615a4fdd4fa172f824594))
  :named refinement_kinding_Tm_refine_04d1f89a4d6615a4fdd4fa172f824594))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x2)))
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
      (Valid
       ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x2 x_bb4e1c9af0265270f8e7a5f250f730e2_0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x2)))
    :qid refinement_interpretation_Tm_refine_04d1f89a4d6615a4fdd4fa172f824594))
  :named refinement_interpretation_Tm_refine_04d1f89a4d6615a4fdd4fa172f824594))
; haseq for Tm_refine_04d1f89a4d6615a4fdd4fa172f824594
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x0))))
    :qid haseqTm_refine_04d1f89a4d6615a4fdd4fa172f824594))
  :named haseqTm_refine_04d1f89a4d6615a4fdd4fa172f824594))
(declare-fun FStar.Fin.pigeonhole (Term Term) Term)

(declare-fun Tm_refine_03436d9988ec9077ee9c79c3f9445e38 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1) (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1) (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named refinement_kinding_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)))
      (let ((@lb4 @x1))
       ;; def=FStar.Fin.fsti(75,32-75,70); use=FStar.Fin.fst(46,8-46,18)
       (and
        ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fst(46,8-46,18)
        (<
         (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
        ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Fin.fst(46,8-46,18)
        (=
         (FStar.Seq.Base.index
          U_zero
          (FStar.Fin.under @x2)
          @x3
          (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
         (FStar.Seq.Base.index
          U_zero
          (FStar.Fin.under @x2)
          @x3
          (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named refinement_interpretation_Tm_refine_03436d9988ec9077ee9c79c3f9445e38))
; haseq for Tm_refine_03436d9988ec9077ee9c79c3f9445e38
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(73,11-73,26); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1))))
    :qid haseqTm_refine_03436d9988ec9077ee9c79c3f9445e38))
  :named haseqTm_refine_03436d9988ec9077ee9c79c3f9445e38))
; s: S.seq (under n) {n << n} -> Pure (in_ s & in_ s)
(declare-fun Tm_arrow_32a6b482335ab57aed30d56939c85cb2 () Term)
; kinding_Tm_arrow_32a6b482335ab57aed30d56939c85cb2
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_32a6b482335ab57aed30d56939c85cb2 (Tm_type U_zero))
  :named kinding_Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(46,8-55,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_32a6b482335ab57aed30d56939c85cb2)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
    :qid FStar.Fin_pre_typing_Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
  :named FStar.Fin_pre_typing_Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
; interpretation_Tm_arrow_32a6b482335ab57aed30d56939c85cb2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(46,8-55,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_32a6b482335ab57aed30d56939c85cb2)
     (and
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(46,8-55,29)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fst(46,8-46,18)
          (>
           (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.Fin.under @x1) @x2))
           (BoxInt_proj_0 @x1))
          (HasType @x1 Prims.nat)
          (HasType @x2 (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x1)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x1) @x2)
          (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Fin_interpretation_Tm_arrow_32a6b482335ab57aed30d56939c85cb2.1))
      (IsTotFun @x0)
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(46,8-55,29)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Fin_interpretation_Tm_arrow_32a6b482335ab57aed30d56939c85cb2.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
    :qid FStar.Fin_interpretation_Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
  :named FStar.Fin_interpretation_Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
(declare-fun FStar.Fin.pigeonhole@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(46,8-46,18); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT FStar.Fin.pigeonhole@tok @x0) @x1) (FStar.Fin.pigeonhole @x0 @x1))
    :pattern ((ApplyTT (ApplyTT FStar.Fin.pigeonhole@tok @x0) @x1))
    :qid token_correspondence_FStar.Fin.pigeonhole))
  :named token_correspondence_FStar.Fin.pigeonhole))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(46,8-46,18); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Fin.pigeonhole@tok Tm_arrow_32a6b482335ab57aed30d56939c85cb2))
     ;; def=FStar.Fin.fst(46,8-46,18); use=FStar.Fin.fst(46,8-46,18)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT FStar.Fin.pigeonhole@tok @x1) @x2) (FStar.Fin.pigeonhole @x1 @x2))
       :pattern ((FStar.Fin.pigeonhole @x1 @x2))
       :qid function_token_typing_FStar.Fin.pigeonhole.1)))
    :pattern ((ApplyTT @x0 FStar.Fin.pigeonhole@tok))
    :qid function_token_typing_FStar.Fin.pigeonhole))
  :named function_token_typing_FStar.Fin.pigeonhole))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(46,8-46,18); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fst(46,8-46,18)
      (>
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.Fin.under @x0) @x1))
       (BoxInt_proj_0 @x0))
      (HasType @x0 Prims.nat)
      (HasType @x1 (Tm_refine_04d1f89a4d6615a4fdd4fa172f824594 @x0)))
     (HasType (FStar.Fin.pigeonhole @x0 @x1) (Tm_refine_03436d9988ec9077ee9c79c3f9445e38 @x0 @x1)))
    :pattern ((FStar.Fin.pigeonhole @x0 @x1))
    :qid typing_FStar.Fin.pigeonhole))
  :named typing_FStar.Fin.pigeonhole))
(declare-fun label_50 () Bool)
(declare-fun label_49 () Bool)
(declare-fun label_48 () Bool)
(declare-fun label_47 () Bool)
(declare-fun label_46 () Bool)
(declare-fun label_45 () Bool)
(declare-fun label_44 () Bool)
(declare-fun label_43 () Bool)
(declare-fun label_42 () Bool)
(declare-fun label_41 () Bool)
(declare-fun label_40 () Bool)
(declare-fun label_39 () Bool)
(declare-fun label_38 () Bool)
(declare-fun label_37 () Bool)
(declare-fun label_36 () Bool)
(declare-fun label_35 () Bool)
(declare-fun label_34 () Bool)
(declare-fun label_33 () Bool)
(declare-fun label_32 () Bool)
(declare-fun label_31 () Bool)
(declare-fun label_30 () Bool)
(declare-fun label_29 () Bool)
(declare-fun label_28 () Bool)
(declare-fun label_27 () Bool)
(declare-fun label_26 () Bool)
(declare-fun label_25 () Bool)
(declare-fun label_24 () Bool)
(declare-fun label_23 () Bool)
(declare-fun label_22 () Bool)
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
; _: under n -> bool
(declare-fun Tm_arrow_adde90392a79396ee4db69159ac1a64e () Term)
; kinding_Tm_arrow_adde90392a79396ee4db69159ac1a64e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_adde90392a79396ee4db69159ac1a64e (Tm_type U_zero))
  :named kinding_Tm_arrow_adde90392a79396ee4db69159ac1a64e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(46,39-46,48); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_adde90392a79396ee4db69159ac1a64e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_adde90392a79396ee4db69159ac1a64e))
    :qid FStar.Fin_pre_typing_Tm_arrow_adde90392a79396ee4db69159ac1a64e))
  :named FStar.Fin_pre_typing_Tm_arrow_adde90392a79396ee4db69159ac1a64e))
; interpretation_Tm_arrow_adde90392a79396ee4db69159ac1a64e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(46,39-46,48); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_adde90392a79396ee4db69159ac1a64e)
     (and
      ;; def=FStar.Fin.fst(46,39-46,48); use=FStar.Fin.fst(47,3-55,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0))
         (HasType (ApplyTT @x0 @x1) Prims.bool))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Fin_interpretation_Tm_arrow_adde90392a79396ee4db69159ac1a64e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_adde90392a79396ee4db69159ac1a64e))
    :qid FStar.Fin_interpretation_Tm_arrow_adde90392a79396ee4db69159ac1a64e))
  :named FStar.Fin_interpretation_Tm_arrow_adde90392a79396ee4db69159ac1a64e))

(declare-fun Tm_abs_2e08bd0bf524fa64213342fa76edc7be (Term) Term)
; typing_Tm_abs_2e08bd0bf524fa64213342fa76edc7be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(49,28-49,34); use=FStar.Fin.fst(49,28-49,34)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x0)
     Tm_arrow_adde90392a79396ee4db69159ac1a64e)
    :pattern ((Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x0))
    :qid typing_Tm_abs_2e08bd0bf524fa64213342fa76edc7be))
  :named typing_Tm_abs_2e08bd0bf524fa64213342fa76edc7be))
; interpretation_Tm_abs_2e08bd0bf524fa64213342fa76edc7be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(49,28-49,34); use=FStar.Fin.fst(49,28-49,34)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x1) @x0)
     (Prims.op_Equality (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0) @x0 @x1))
    :pattern ((ApplyTT (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x1) @x0))
    :qid interpretation_Tm_abs_2e08bd0bf524fa64213342fa76edc7be))
  :named interpretation_Tm_abs_2e08bd0bf524fa64213342fa76edc7be))




(declare-fun Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Fin.fst(52,16-52,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Fin.fst(52,16-52,26)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f))
    :qid refinement_interpretation_Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f))
  :named refinement_interpretation_Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f))
; haseq for Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_dbafcf6ee852392ba6d4465af96e1a6f))
(declare-fun Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Fin.fst(52,16-52,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(52,16-52,26)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
         x_5d5fd0f2e904fba78f4deddbfe99dd25_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308))
    :qid refinement_interpretation_Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308))
  :named refinement_interpretation_Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308))
; haseq for Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_3eb8a1a531ec35bfe0985a0107cbf308))

; i: nat{i < n} -> under (n - 1)
(declare-fun Tm_arrow_322df144266945126a08594935e7e035 () Term)
; kinding_Tm_arrow_322df144266945126a08594935e7e035
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_322df144266945126a08594935e7e035 (Tm_type U_zero))
  :named kinding_Tm_arrow_322df144266945126a08594935e7e035))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Fin.fst(51,14-55,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_322df144266945126a08594935e7e035)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_322df144266945126a08594935e7e035))
    :qid FStar.Fin_pre_typing_Tm_arrow_322df144266945126a08594935e7e035))
  :named FStar.Fin_pre_typing_Tm_arrow_322df144266945126a08594935e7e035))
; interpretation_Tm_arrow_322df144266945126a08594935e7e035
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Fin.fst(51,14-55,29)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_322df144266945126a08594935e7e035)
     (and
      ;; def=FStar.Seq.Base.fsti(39,65-39,82); use=FStar.Fin.fst(51,14-55,29)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f)
         (HasType
          (ApplyTT @x0 @x1)
          (FStar.Fin.under (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Fin_interpretation_Tm_arrow_322df144266945126a08594935e7e035.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_322df144266945126a08594935e7e035))
    :qid FStar.Fin_interpretation_Tm_arrow_322df144266945126a08594935e7e035))
  :named FStar.Fin_interpretation_Tm_arrow_322df144266945126a08594935e7e035))





(declare-fun Tm_abs_730782d09fac4e28fe43b74cdc185bad (Term) Term)
; typing_Tm_abs_730782d09fac4e28fe43b74cdc185bad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(53,44-54,65); use=FStar.Fin.fst(52,16-52,26)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x0)
     Tm_arrow_322df144266945126a08594935e7e035)
    :pattern ((Tm_abs_730782d09fac4e28fe43b74cdc185bad @x0))
    :qid typing_Tm_abs_730782d09fac4e28fe43b74cdc185bad))
  :named typing_Tm_abs_730782d09fac4e28fe43b74cdc185bad))
; interpretation_Tm_abs_730782d09fac4e28fe43b74cdc185bad
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(53,44-54,65); use=FStar.Fin.fst(52,16-52,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x1) @x0)
     (let
       ((@lb2
         (Prims.op_LessThan
          (FStar.Seq.Base.index
           U_zero
           (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
           x_5d5fd0f2e904fba78f4deddbfe99dd25_1
           (Prims.op_Addition @x0 (BoxInt 1)))
          @x1)))
      (ite
       (= @lb2 (BoxBool true))
       (FStar.Seq.Base.index
        U_zero
        (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
        x_5d5fd0f2e904fba78f4deddbfe99dd25_1
        (Prims.op_Addition @x0 (BoxInt 1)))
       (Prims.op_Subtraction
        (FStar.Seq.Base.index
         U_zero
         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
         (Prims.op_Addition @x0 (BoxInt 1)))
        (BoxInt 1)))))
    :pattern ((ApplyTT (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x1) @x0))
    :qid interpretation_Tm_abs_730782d09fac4e28fe43b74cdc185bad))
  :named interpretation_Tm_abs_730782d09fac4e28fe43b74cdc185bad))












(declare-fun Tm_refine_8de4f19e7f3690bf2265bafd8841c613 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_8de4f19e7f3690bf2265bafd8841c613 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_8de4f19e7f3690bf2265bafd8841c613))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(52,16-52,26)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_8de4f19e7f3690bf2265bafd8841c613)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Seq.Base.seq
        U_zero
        (FStar.Fin.under (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))))
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(52,16-52,26)
      (Valid
       ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(52,16-52,26)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
        x_bb4e1c9af0265270f8e7a5f250f730e2_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_8de4f19e7f3690bf2265bafd8841c613))
    :qid refinement_interpretation_Tm_refine_8de4f19e7f3690bf2265bafd8841c613))
  :named refinement_interpretation_Tm_refine_8de4f19e7f3690bf2265bafd8841c613))
; haseq for Tm_refine_8de4f19e7f3690bf2265bafd8841c613
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_8de4f19e7f3690bf2265bafd8841c613))
   (Valid
    (Prims.hasEq
     U_zero
     (FStar.Seq.Base.seq
      U_zero
      (FStar.Fin.under (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))))))
  :named haseqTm_refine_8de4f19e7f3690bf2265bafd8841c613))






































































(declare-fun Tm_refine_84d2c92ea503e0722023db9af50fea54 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_84d2c92ea503e0722023db9af50fea54 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_84d2c92ea503e0722023db9af50fea54))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(65,34-65,68); use=FStar.Fin.fst(49,11-49,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_84d2c92ea503e0722023db9af50fea54)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Fin.fsti(65,42-65,48); use=FStar.Fin.fst(49,11-49,15)
      (<= (BoxInt_proj_0 (BoxInt 1)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Fin.fsti(65,52-65,66); use=FStar.Fin.fst(49,11-49,15)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Seq.Base.length
         U_zero
         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
         x_5d5fd0f2e904fba78f4deddbfe99dd25_1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_84d2c92ea503e0722023db9af50fea54))
    :qid refinement_interpretation_Tm_refine_84d2c92ea503e0722023db9af50fea54))
  :named refinement_interpretation_Tm_refine_84d2c92ea503e0722023db9af50fea54))
; haseq for Tm_refine_84d2c92ea503e0722023db9af50fea54
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_84d2c92ea503e0722023db9af50fea54))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_84d2c92ea503e0722023db9af50fea54))



(declare-fun Tm_abs_4659c1da4e7a26ab7948a950ff01783f () Term)
; typing_Tm_abs_4659c1da4e7a26ab7948a950ff01783f
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_4659c1da4e7a26ab7948a950ff01783f Tm_arrow_adde90392a79396ee4db69159ac1a64e)
  :named typing_Tm_abs_4659c1da4e7a26ab7948a950ff01783f))
; interpretation_Tm_abs_4659c1da4e7a26ab7948a950ff01783f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(49,28-49,34); use=FStar.Fin.fst(49,28-49,34)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_4659c1da4e7a26ab7948a950ff01783f @x0)
     (Prims.op_Equality
      (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
      @x0
      (FStar.Seq.Base.index
       U_zero
       (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
       x_5d5fd0f2e904fba78f4deddbfe99dd25_1
       (BoxInt 0))))
    :pattern ((ApplyTT Tm_abs_4659c1da4e7a26ab7948a950ff01783f @x0))
    :qid interpretation_Tm_abs_4659c1da4e7a26ab7948a950ff01783f))
  :named interpretation_Tm_abs_4659c1da4e7a26ab7948a950ff01783f))



(declare-fun Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016 () Term)
; typing_Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016 Tm_arrow_322df144266945126a08594935e7e035)
  :named typing_Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016))
; interpretation_Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(53,44-54,65); use=FStar.Fin.fst(53,44-54,65)
  (forall ((@x0 Term))
   (! (=
     (ApplyTT Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016 @x0)
     (let
       ((@lb1
         (Prims.op_LessThan
          (FStar.Seq.Base.index
           U_zero
           (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
           x_5d5fd0f2e904fba78f4deddbfe99dd25_1
           (Prims.op_Addition @x0 (BoxInt 1)))
          (FStar.Seq.Base.index
           U_zero
           (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
           x_5d5fd0f2e904fba78f4deddbfe99dd25_1
           (BoxInt 0)))))
      (ite
       (= @lb1 (BoxBool true))
       (FStar.Seq.Base.index
        U_zero
        (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
        x_5d5fd0f2e904fba78f4deddbfe99dd25_1
        (Prims.op_Addition @x0 (BoxInt 1)))
       (Prims.op_Subtraction
        (FStar.Seq.Base.index
         U_zero
         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
         (Prims.op_Addition @x0 (BoxInt 1)))
        (BoxInt 1)))))
    :pattern ((ApplyTT Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016 @x0))
    :qid interpretation_Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016))
  :named interpretation_Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016))
; Encoding query formula : forall (p: Prims.pure_post (FStar.Fin.in_ s & FStar.Fin.in_ s)).
;   FStar.Seq.Base.length s > n /\
;   (forall (pure_result: FStar.Fin.in_ s & FStar.Fin.in_ s).
;       (let i1, i2 = pure_result in
;         i1 < i2 /\ FStar.Seq.Base.index s i1 = FStar.Seq.Base.index s i2) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post (FStar.Fin.in_ s & FStar.Fin.in_ s)).
;       (forall (x: FStar.Fin.in_ s & FStar.Fin.in_ s). {:pattern Prims.guard_free (k x)}
;           (x ==
;             (match n = 1 with
;               | true -> 0, 1
;               | _ ->
;                 (match FStar.Fin.find s (fun k -> k = FStar.Seq.Base.index s 0) 1 with
;                   | FStar.Pervasives.Native.Some i -> 0, i
;                   | FStar.Pervasives.Native.None  ->
;                     (let i1, i2 =
;                         FStar.Fin.pigeonhole (FStar.Seq.Base.init n
;                               (fun i ->
;                                   (match
;                                       FStar.Seq.Base.index s (i + 1) < FStar.Seq.Base.index s 0
;                                     with
;                                     | true -> FStar.Seq.Base.index s (i + 1)
;                                     | _ -> FStar.Seq.Base.index s (i + 1) - 1)
;                                   <:
;                                   FStar.Fin.under (n - 1)))
;                       in
;                       i1 + 1, i2 + 1)
;                     <:
;                     FStar.Fin.in_ s & FStar.Fin.in_ s)
;                 <:
;                 FStar.Fin.in_ s & FStar.Fin.in_ s) ==>
;             (forall (return_val: FStar.Fin.in_ s & FStar.Fin.in_ s).
;                 return_val == x ==> p return_val)) ==>
;           k x) ==>
;       (n = 1 == true ==>
;         0 < FStar.Seq.Base.length s /\
;         (forall (any_result: Prims.int).
;             0 == any_result ==>
;             1 < FStar.Seq.Base.length s /\
;             (forall (any_result: Prims.int).
;                 1 == any_result ==>
;                 (forall (any_result: FStar.Fin.in_ s & FStar.Fin.in_ s). k any_result)))) /\
;       (~(n = 1 = true) ==>
;         (forall (b: Prims.bool).
;             n = 1 == b ==>
;             0 < FStar.Seq.Base.length s /\
;             (forall (any_result: Prims.int).
;                 0 == any_result ==>
;                 (forall (any_result: FStar.Fin.under n).
;                     FStar.Seq.Base.index s 0 == any_result ==>
;                     (forall (k: FStar.Fin.under n).
;                         (* - Could not prove post-condition *) Prims.hasEq (FStar.Fin.under n)) /\
;                     (forall (any_result: (_: FStar.Fin.under n -> Prims.bool)).
;                         (fun k -> k = any_result) == any_result ==>
;                         1 < FStar.Seq.Base.length s /\
;                         (forall (any_result: Prims.int).
;                             1 == any_result ==>
;                             (forall (pure_result: FStar.Pervasives.Native.option (FStar.Fin.in_ s)).
;                                 (match pure_result with
;                                   | FStar.Pervasives.Native.None  ->
;                                     forall (k: Prims.nat{1 <= k /\ k < FStar.Seq.Base.length s}).
;                                       FStar.Seq.Base.index s k = any_result == false
;                                   | FStar.Pervasives.Native.Some j ->
;                                     1 <= j /\ FStar.Seq.Base.index s j = any_result) ==>
;                                 FStar.Fin.find s (fun k -> k = any_result) 1 == pure_result ==>
;                                 (forall (k: Prims.pure_post (FStar.Fin.in_ s & FStar.Fin.in_ s)).
;                                     (forall (x: FStar.Fin.in_ s & FStar.Fin.in_ s).
;                                         {:pattern Prims.guard_free (k x)}
;                                         k x ==> k x) ==>
;                                     (~(Some? (FStar.Fin.find s (fun k -> k = any_result) 1)) /\
;                                       ~(None? (FStar.Fin.find s (fun k -> k = any_result) 1)) ==>
;                                       Prims.l_False) /\
;                                     (forall (b: FStar.Fin.in_ s).
;                                         FStar.Fin.find s (fun k -> k = any_result) 1 ==
;                                         FStar.Pervasives.Native.Some b ==>
;                                         0 < FStar.Seq.Base.length s /\
;                                         (forall (any_result: Prims.int).
;                                             0 == any_result ==>
;                                             (forall (any_result: FStar.Fin.in_ s & FStar.Fin.in_ s).
;                                                 k any_result))) /\
;                                     (~(Some? (FStar.Fin.find s (fun k -> k = any_result) 1)) ==>
;                                       FStar.Fin.find s (fun k -> k = any_result) 1 ==
;                                       FStar.Pervasives.Native.None ==>
;                                       (forall (i: Prims.nat{i < n}).
;                                           (* - Could not prove post-condition *)
;                                           i + 1 >= 0 /\ i + 1 < FStar.Seq.Base.length s /\
;                                           (forall (return_val:
;                                               i: Prims.nat{i < FStar.Seq.Base.length s}).
;                                               return_val == i + 1 ==>
;                                               (forall (any_result: FStar.Fin.under n).
;                                                   FStar.Seq.Base.index s (i + 1) == any_result ==>
;                                                   (forall (k:
;                                                       Prims.pure_post (FStar.Fin.under (n - 1))).
;                                                       (forall (x: FStar.Fin.under (n - 1)).
;                                                           {:pattern Prims.guard_free (k x)}
;                                                           k x) ==>
;                                                       (any_result < any_result == true ==>
;                                                         any_result < n ==> any_result < n - 1) /\
;                                                       (~(any_result < any_result = true) ==>
;                                                         (forall (b: Prims.bool).
;                                                             any_result < any_result == b ==>
;                                                             any_result - 1 >= 0 /\
;                                                             any_result - 1 < n - 1)))))) /\
;                                       (forall (any_result:
;                                           (i: Prims.nat{i < n} -> FStar.Fin.under (n - 1))).
;                                           (fun i ->
;                                               (match
;                                                   FStar.Seq.Base.index s (i + 1) < any_result
;                                                 with
;                                                 | true -> FStar.Seq.Base.index s (i + 1)
;                                                 | _ -> FStar.Seq.Base.index s (i + 1) - 1)
;                                               <:
;                                               FStar.Fin.under (n - 1)) ==
;                                           any_result ==>
;                                           (forall (any_result:
;                                               FStar.Seq.Base.seq (FStar.Fin.under (n - 1))).
;                                               FStar.Seq.Base.init n
;                                                 (fun i ->
;                                                     (match
;                                                         FStar.Seq.Base.index s (i + 1) < any_result
;                                                       with
;                                                       | true -> FStar.Seq.Base.index s (i + 1)
;                                                       | _ -> FStar.Seq.Base.index s (i + 1) - 1)
;                                                     <:
;                                                     FStar.Fin.under (n - 1)) ==
;                                               any_result ==>
;                                               (forall (any_result: Type0).
;                                                   FStar.Fin.in_ (FStar.Seq.Base.init n
;                                                         (fun i ->
;                                                             (match
;                                                                 FStar.Seq.Base.index s (i + 1) <
;                                                                 any_result
;                                                               with
;                                                               | true ->
;                                                                 FStar.Seq.Base.index s (i + 1)
;                                                               | _ ->
;                                                                 FStar.Seq.Base.index s (i + 1) - 1)
;                                                             <:
;                                                             FStar.Fin.under (n - 1))) ==
;                                                   any_result ==>
;                                                   (forall (i: Prims.nat{i < n}).
;                                                       (* - Could not prove post-condition *)
;                                                       i + 1 >= 0 /\ i + 1 < FStar.Seq.Base.length s /\
;                                                       (forall (return_val:
;                                                           i: Prims.nat{i < FStar.Seq.Base.length s})
;                                                         .
;                                                           return_val == i + 1 ==>
;                                                           (forall (any_result: FStar.Fin.under n).
;                                                               FStar.Seq.Base.index s (i + 1) ==
;                                                               any_result ==>
;                                                               (forall (k:
;                                                                   Prims.pure_post (FStar.Fin.under (n -
;                                                                           1))).
;                                                                   (forall (x:
;                                                                       FStar.Fin.under (n - 1)).
;                                                                       {:pattern
;                                                                       Prims.guard_free (k x)}
;                                                                       k x) ==>
;                                                                   (any_result < any_result == true ==>
;                                                                     any_result < n ==>
;                                                                     any_result < n - 1) /\
;                                                                   (~(any_result < any_result = true) ==>
;                                                                     (forall (b: Prims.bool).
;                                                                         any_result < any_result == b ==>
;                                                                         any_result - 1 >= 0 /\
;                                                                         any_result - 1 < n - 1))))))
;                                               ))) /\
;                                       (n - 1 >= 0) /\
;                                       (forall (return_val: Prims.nat).
;                                           return_val == n - 1 ==>
;                                           (forall (i: Prims.nat{i < n}).
;                                               (* - Could not prove post-condition *)
;                                               i + 1 >= 0 /\ i + 1 < FStar.Seq.Base.length s /\
;                                               (forall (return_val:
;                                                   i: Prims.nat{i < FStar.Seq.Base.length s}).
;                                                   return_val == i + 1 ==>
;                                                   (forall (any_result: FStar.Fin.under n).
;                                                       FStar.Seq.Base.index s (i + 1) == any_result ==>
;                                                       (forall (k:
;                                                           Prims.pure_post (FStar.Fin.under (n - 1)))
;                                                         .
;                                                           (forall (x: FStar.Fin.under (n - 1)).
;                                                               {:pattern Prims.guard_free (k x)}
;                                                               k x) ==>
;                                                           (any_result < any_result == true ==>
;                                                             any_result < n ==> any_result < n - 1) /\
;                                                           (~(any_result < any_result = true) ==>
;                                                             (forall (b: Prims.bool).
;                                                                 any_result < any_result == b ==>
;                                                                 any_result - 1 >= 0 /\
;                                                                 any_result - 1 < n - 1)))))) /\
;                                           (forall (any_result:
;                                               (i: Prims.nat{i < n} -> FStar.Fin.under (n - 1))).
;                                               (fun i ->
;                                                   (match
;                                                       FStar.Seq.Base.index s (i + 1) < any_result
;                                                     with
;                                                     | true -> FStar.Seq.Base.index s (i + 1)
;                                                     | _ -> FStar.Seq.Base.index s (i + 1) - 1)
;                                                   <:
;                                                   FStar.Fin.under (n - 1)) ==
;                                               any_result ==>
;                                               (forall (any_result:
;                                                   FStar.Seq.Base.seq (FStar.Fin.under (n - 1))).
;                                                   FStar.Seq.Base.init n
;                                                     (fun i ->
;                                                         (match
;                                                             FStar.Seq.Base.index s (i + 1) <
;                                                             any_result
;                                                           with
;                                                           | true -> FStar.Seq.Base.index s (i + 1)
;                                                           | _ -> FStar.Seq.Base.index s (i + 1) - 1)
;                                                         <:
;                                                         FStar.Fin.under (n - 1)) ==
;                                                   any_result ==>
;                                                   n - 1 << n /\
;                                                   (forall (return_val:
;                                                       s:
;                                                       FStar.Seq.Base.seq (FStar.Fin.under (n - 1))
;                                                         {n - 1 << n}).
;                                                       return_val ==
;                                                       FStar.Seq.Base.init n
;                                                         (fun i ->
;                                                             (match
;                                                                 FStar.Seq.Base.index s (i + 1) <
;                                                                 any_result
;                                                               with
;                                                               | true ->
;                                                                 FStar.Seq.Base.index s (i + 1)
;                                                               | _ ->
;                                                                 FStar.Seq.Base.index s (i + 1) - 1)
;                                                             <:
;                                                             FStar.Fin.under (n - 1)) ==>
;                                                       FStar.Seq.Base.init n
;                                                         (fun i ->
;                                                             (match
;                                                                 FStar.Seq.Base.index s (i + 1) <
;                                                                 any_result
;                                                               with
;                                                               | true ->
;                                                                 FStar.Seq.Base.index s (i + 1)
;                                                               | _ ->
;                                                                 FStar.Seq.Base.index s (i + 1) - 1)
;                                                             <:
;                                                             FStar.Fin.under (n - 1)) ==
;                                                       return_val ==>
;                                                       FStar.Seq.Base.length (FStar.Seq.Base.init n
;                                                             (fun i ->
;                                                                 (match
;                                                                     FStar.Seq.Base.index s (i + 1) <
;                                                                     any_result
;                                                                   with
;                                                                   | true ->
;                                                                     FStar.Seq.Base.index s (i + 1)
;                                                                   | _ ->
;                                                                     FStar.Seq.Base.index s (i + 1) -
;                                                                     1)
;                                                                 <:
;                                                                 FStar.Fin.under (n - 1))) >
;                                                       n - 1 /\
;                                                       (forall (pure_result:
;                                                           FStar.Fin.in_ (FStar.Seq.Base.init n
;                                                                 (fun i ->
;                                                                     (match
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1) <
;                                                                         any_result
;                                                                       with
;                                                                       | true ->
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1)
;                                                                       | _ ->
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1) -
;                                                                         1)
;                                                                     <:
;                                                                     FStar.Fin.under (n - 1))) &
;                                                           FStar.Fin.in_ (FStar.Seq.Base.init n
;                                                                 (fun i ->
;                                                                     (match
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1) <
;                                                                         any_result
;                                                                       with
;                                                                       | true ->
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1)
;                                                                       | _ ->
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1) -
;                                                                         1)
;                                                                     <:
;                                                                     FStar.Fin.under (n - 1)))).
;                                                           (let i1, i2 = pure_result in
;                                                             i1 < i2 /\
;                                                             FStar.Seq.Base.index (FStar.Seq.Base.init
;                                                                   n
;                                                                   (fun i ->
;                                                                       (match
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) <
;                                                                           any_result
;                                                                         with
;                                                                         | true ->
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1)
;                                                                         | _ ->
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) -
;                                                                           1)
;                                                                       <:
;                                                                       FStar.Fin.under (n - 1)))
;                                                               i1 =
;                                                             FStar.Seq.Base.index (FStar.Seq.Base.init
;                                                                   n
;                                                                   (fun i ->
;                                                                       (match
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) <
;                                                                           any_result
;                                                                         with
;                                                                         | true ->
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1)
;                                                                         | _ ->
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) -
;                                                                           1)
;                                                                       <:
;                                                                       FStar.Fin.under (n - 1)))
;                                                               i2) ==>
;                                                           FStar.Fin.pigeonhole (FStar.Seq.Base.init n
;                                                                 (fun i ->
;                                                                     (match
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1) <
;                                                                         any_result
;                                                                       with
;                                                                       | true ->
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1)
;                                                                       | _ ->
;                                                                         FStar.Seq.Base.index s
;                                                                           (i + 1) -
;                                                                         1)
;                                                                     <:
;                                                                     FStar.Fin.under (n - 1))) ==
;                                                           pure_result ==>
;                                                           (forall (i: Prims.nat{i < n}).
;                                                               (* - Could not prove post-condition *)
;                                                               i + 1 >= 0 /\
;                                                               i + 1 < FStar.Seq.Base.length s /\
;                                                               (forall (return_val:
;                                                                   i:
;                                                                   Prims.nat
;                                                                     {i < FStar.Seq.Base.length s}).
;                                                                   return_val == i + 1 ==>
;                                                                   (forall (any_result:
;                                                                       FStar.Fin.under n).
;                                                                       FStar.Seq.Base.index s (i + 1) ==
;                                                                       any_result ==>
;                                                                       (forall (return_val:
;                                                                           FStar.Fin.under n).
;                                                                           return_val ==
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) ==>
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) ==
;                                                                           return_val ==>
;                                                                           (forall (any_result:
;                                                                               Prims.bool).
;                                                                               FStar.Seq.Base.index s
;                                                                                 (i + 1) <
;                                                                               any_result ==
;                                                                               any_result ==>
;                                                                               (forall (k:
;                                                                                   Prims.pure_post (FStar.Fin.under
;                                                                                         (n - 1))).
;                                                                                   (forall (x:
;                                                                                       FStar.Fin.under
;                                                                                         (n - 1)).
;                                                                                       {:pattern
; 
;                                                                                         Prims.guard_free
;                                                                                           (k x)}
;                                                                                       k x) ==>
;                                                                                   (FStar.Seq.Base.index
;                                                                                       s
;                                                                                       (i + 1) <
;                                                                                     any_result ==
;                                                                                     true ==>
;                                                                                     i + 1 >= 0 /\
;                                                                                     i + 1 <
;                                                                                     FStar.Seq.Base.length
;                                                                                       s /\
;                                                                                     (forall (return_val:
;                                                                                         i:
;                                                                                         Prims.nat
;                                                                                           { i <
;                                                                                             FStar.Seq.Base.length
;                                                                                               s }).
;                                                                                         return_val ==
;                                                                                         i + 1 ==>
;                                                                                         (forall (any_result:
;                                                                                             FStar.Fin.under
;                                                                                               n).
;                                                                                             FStar.Seq.Base.index
;                                                                                               s
;                                                                                               (i + 1
;                                                                                               ) ==
;                                                                                             any_result ==>
;                                                                                             FStar.Seq.Base.index
;                                                                                               s
;                                                                                               (i + 1
;                                                                                               ) <
;                                                                                             n ==>
;                                                                                             FStar.Seq.Base.index
;                                                                                               s
;                                                                                               (i + 1
;                                                                                               ) <
;                                                                                             n - 1))) /\
;                                                                                   (~(FStar.Seq.Base.index
;                                                                                         s
;                                                                                         (i + 1) <
;                                                                                       any_result =
;                                                                                       true) ==>
;                                                                                     (forall (b:
;                                                                                         Prims.bool).
;                                                                                         FStar.Seq.Base.index
;                                                                                           s
;                                                                                           (i + 1) <
;                                                                                         any_result ==
;                                                                                         b ==>
;                                                                                         i + 1 >= 0 /\
;                                                                                         i + 1 <
;                                                                                         FStar.Seq.Base.length
;                                                                                           s /\
;                                                                                         (forall (return_val:
;                                                                                             i:
;                                                                                             Prims.nat
;                                                                                               { i <
;                                                                                                 FStar.Seq.Base.length
;                                                                                                   s
;                                                                                               }).
;                                                                                             return_val ==
;                                                                                             i + 1 ==>
;                                                                                             (forall (any_result:
;                                                                                                 FStar.Fin.under
;                                                                                                   n)
;                                                                                               .
;                                                                                                 FStar.Seq.Base.index
;                                                                                                   s
;                                                                                                   (i +
;                                                                                                     1
;                                                                                                   ) ==
;                                                                                                 any_result ==>
;                                                                                                 (forall
;                                                                                                     (return_val:
;                                                                                                     FStar.Fin.under
;                                                                                                       n
;                                                                                                     )
;                                                                                                   .
;                                                                                                     return_val ==
;                                                                                                     FStar.Seq.Base.index
;                                                                                                       s
;                                                                                                       (
;                                                                                                         i +
;                                                                                                         1
;                                                                                                       )
;                                                                                                      ==>
;                                                                                                     FStar.Seq.Base.index
;                                                                                                       s
;                                                                                                       (
;                                                                                                         i +
;                                                                                                         1
;                                                                                                       )
;                                                                                                      ==
;                                                                                                     return_val ==>
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (any_result:
;                                                                                                         Prims.int)
;                                                                                                       .
;                                                                                                         FStar.Seq.Base.index
;                                                                                                           s
;                                                                                                           (
;                                                                                                             i +
;                                                                                                             1
;                                                                                                           )
;                                                                                                          -
;                                                                                                         1 ==
;                                                                                                         any_result ==>
;                                                                                                         FStar.Seq.Base.index
;                                                                                                           s
;                                                                                                           (
;                                                                                                             i +
;                                                                                                             1
;                                                                                                           )
;                                                                                                          -
;                                                                                                         1 >=
;                                                                                                         0 /\
;                                                                                                         FStar.Seq.Base.index
;                                                                                                           s
;                                                                                                           (
;                                                                                                             i +
;                                                                                                             1
;                                                                                                           )
;                                                                                                          -
;                                                                                                         1 <
;                                                                                                         n -
;                                                                                                         1
;                                                                                                     )
;                                                                                                 ))))
;                                                                                   ))))))) /\
;                                                           (forall (i: Prims.nat{i < n}).
;                                                               (* - Could not prove post-condition *)
;                                                               i + 1 >= 0 /\
;                                                               i + 1 < FStar.Seq.Base.length s /\
;                                                               (forall (return_val:
;                                                                   i:
;                                                                   Prims.nat
;                                                                     {i < FStar.Seq.Base.length s}).
;                                                                   return_val == i + 1 ==>
;                                                                   (forall (any_result:
;                                                                       FStar.Fin.under n).
;                                                                       FStar.Seq.Base.index s (i + 1) ==
;                                                                       any_result ==>
;                                                                       (forall (return_val:
;                                                                           FStar.Fin.under n).
;                                                                           return_val ==
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) ==>
;                                                                           FStar.Seq.Base.index s
;                                                                             (i + 1) ==
;                                                                           return_val ==>
;                                                                           (forall (any_result:
;                                                                               Prims.bool).
;                                                                               FStar.Seq.Base.index s
;                                                                                 (i + 1) <
;                                                                               any_result ==
;                                                                               any_result ==>
;                                                                               (forall (k:
;                                                                                   Prims.pure_post (FStar.Fin.under
;                                                                                         (n - 1))).
;                                                                                   (forall (x:
;                                                                                       FStar.Fin.under
;                                                                                         (n - 1)).
;                                                                                       {:pattern
; 
;                                                                                         Prims.guard_free
;                                                                                           (k x)}
;                                                                                       k x) ==>
;                                                                                   (FStar.Seq.Base.index
;                                                                                       s
;                                                                                       (i + 1) <
;                                                                                     any_result ==
;                                                                                     true ==>
;                                                                                     i + 1 >= 0 /\
;                                                                                     i + 1 <
;                                                                                     FStar.Seq.Base.length
;                                                                                       s /\
;                                                                                     (forall (return_val:
;                                                                                         i:
;                                                                                         Prims.nat
;                                                                                           { i <
;                                                                                             FStar.Seq.Base.length
;                                                                                               s }).
;                                                                                         return_val ==
;                                                                                         i + 1 ==>
;                                                                                         (forall (any_result:
;                                                                                             FStar.Fin.under
;                                                                                               n).
;                                                                                             FStar.Seq.Base.index
;                                                                                               s
;                                                                                               (i + 1
;                                                                                               ) ==
;                                                                                             any_result ==>
;                                                                                             FStar.Seq.Base.index
;                                                                                               s
;                                                                                               (i + 1
;                                                                                               ) <
;                                                                                             n ==>
;                                                                                             FStar.Seq.Base.index
;                                                                                               s
;                                                                                               (i + 1
;                                                                                               ) <
;                                                                                             n - 1))) /\
;                                                                                   (~(FStar.Seq.Base.index
;                                                                                         s
;                                                                                         (i + 1) <
;                                                                                       any_result =
;                                                                                       true) ==>
;                                                                                     (forall (b:
;                                                                                         Prims.bool).
;                                                                                         FStar.Seq.Base.index
;                                                                                           s
;                                                                                           (i + 1) <
;                                                                                         any_result ==
;                                                                                         b ==>
;                                                                                         i + 1 >= 0 /\
;                                                                                         i + 1 <
;                                                                                         FStar.Seq.Base.length
;                                                                                           s /\
;                                                                                         (forall (return_val:
;                                                                                             i:
;                                                                                             Prims.nat
;                                                                                               { i <
;                                                                                                 FStar.Seq.Base.length
;                                                                                                   s
;                                                                                               }).
;                                                                                             return_val ==
;                                                                                             i + 1 ==>
;                                                                                             (forall (any_result:
;                                                                                                 FStar.Fin.under
;                                                                                                   n)
;                                                                                               .
;                                                                                                 FStar.Seq.Base.index
;                                                                                                   s
;                                                                                                   (i +
;                                                                                                     1
;                                                                                                   ) ==
;                                                                                                 any_result ==>
;                                                                                                 (forall
;                                                                                                     (return_val:
;                                                                                                     FStar.Fin.under
;                                                                                                       n
;                                                                                                     )
;                                                                                                   .
;                                                                                                     return_val ==
;                                                                                                     FStar.Seq.Base.index
;                                                                                                       s
;                                                                                                       (
;                                                                                                         i +
;                                                                                                         1
;                                                                                                       )
;                                                                                                      ==>
;                                                                                                     FStar.Seq.Base.index
;                                                                                                       s
;                                                                                                       (
;                                                                                                         i +
;                                                                                                         1
;                                                                                                       )
;                                                                                                      ==
;                                                                                                     return_val ==>
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (any_result:
;                                                                                                         Prims.int)
;                                                                                                       .
;                                                                                                         FStar.Seq.Base.index
;                                                                                                           s
;                                                                                                           (
;                                                                                                             i +
;                                                                                                             1
;                                                                                                           )
;                                                                                                          -
;                                                                                                         1 ==
;                                                                                                         any_result ==>
;                                                                                                         FStar.Seq.Base.index
;                                                                                                           s
;                                                                                                           (
;                                                                                                             i +
;                                                                                                             1
;                                                                                                           )
;                                                                                                          -
;                                                                                                         1 >=
;                                                                                                         0 /\
;                                                                                                         FStar.Seq.Base.index
;                                                                                                           s
;                                                                                                           (
;                                                                                                             i +
;                                                                                                             1
;                                                                                                           )
;                                                                                                          -
;                                                                                                         1 <
;                                                                                                         n -
;                                                                                                         1
;                                                                                                     )
;                                                                                                 ))))
;                                                                                   ))))))) /\
;                                                           (forall (b:
;                                                               FStar.Fin.in_ (FStar.Seq.Base.init n
;                                                                     (fun i ->
;                                                                         (match
;                                                                             FStar.Seq.Base.index s
;                                                                               (i + 1) <
;                                                                             any_result
;                                                                           with
;                                                                           | true ->
;                                                                             FStar.Seq.Base.index s
;                                                                               (i + 1)
;                                                                           | _ ->
;                                                                             FStar.Seq.Base.index s
;                                                                               (i + 1) -
;                                                                             1)
;                                                                         <:
;                                                                         FStar.Fin.under (n - 1))))
;                                                               (b:
;                                                               FStar.Fin.in_ (FStar.Seq.Base.init n
;                                                                     (fun i ->
;                                                                         (match
;                                                                             FStar.Seq.Base.index s
;                                                                               (i + 1) <
;                                                                             any_result
;                                                                           with
;                                                                           | true ->
;                                                                             FStar.Seq.Base.index s
;                                                                               (i + 1)
;                                                                           | _ ->
;                                                                             FStar.Seq.Base.index s
;                                                                               (i + 1) -
;                                                                             1)
;                                                                         <:
;                                                                         FStar.Fin.under (n - 1)))).
;                                                               pure_result == (b, b) ==>
;                                                               b + 1 >= 0 /\
;                                                               b + 1 < FStar.Seq.Base.length s /\
;                                                               (forall (return_val: FStar.Fin.in_ s).
;                                                                   return_val == b + 1 ==>
;                                                                   b + 1 >= 0 /\
;                                                                   b + 1 < FStar.Seq.Base.length s /\
;                                                                   (forall (return_val:
;                                                                       FStar.Fin.in_ s).
;                                                                       return_val == b + 1 ==>
;                                                                       (forall (any_result:
;                                                                           FStar.Fin.in_ s &
;                                                                           FStar.Fin.in_ s).
;                                                                           k any_result))))))))))))))
;                 )))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pigeonhole’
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
   ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         U_zero
         (FStar.Pervasives.Native.tuple2
          U_zero
          U_zero
          (FStar.Fin.in_
           U_zero
           (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
           x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
          (FStar.Fin.in_
           U_zero
           (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
           x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
       ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fst(47,3-55,29)
       (>
        (BoxInt_proj_0
         (FStar.Seq.Base.length
          U_zero
          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
          x_5d5fd0f2e904fba78f4deddbfe99dd25_1))
        (BoxInt_proj_0 x_bb4e1c9af0265270f8e7a5f250f730e2_0))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(47,3-55,29)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or
            label_1
            (HasType
             @x1
             (FStar.Pervasives.Native.tuple2
              U_zero
              U_zero
              (FStar.Fin.in_
               U_zero
               (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
               x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
              (FStar.Fin.in_
               U_zero
               (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
               x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
           (let ((@lb2 @x1))
            ;; def=FStar.Fin.fsti(75,32-75,70); use=FStar.Fin.fst(47,3-55,29)
            (and
             ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fst(47,3-55,29)
             (or
              label_2
              ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fst(47,3-55,29)
              (<
               (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
               (BoxInt_proj_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb2))))
             ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Fin.fst(47,3-55,29)
             (or
              label_3
              ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Fin.fst(47,3-55,29)
              (=
               (FStar.Seq.Base.index
                U_zero
                (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
               (FStar.Seq.Base.index
                U_zero
                (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(47,3-55,29)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(47,3-55,29)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(47,3-55,29)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(47,3-55,29)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(47,3-55,29)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType
           @x1
           (Prims.pure_post
            U_zero
            (FStar.Pervasives.Native.tuple2
             U_zero
             U_zero
             (FStar.Fin.in_
              U_zero
              (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
              x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
             (FStar.Fin.in_
              U_zero
              (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
              x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(47,3-55,29)
          (forall ((@x2 Term))
           (! (implies
             (implies
              ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
              (=
               @x2
               (let
                 ((@lb3
                   (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))))
                (ite
                 (= @lb3 (BoxBool true))
                 (FStar.Pervasives.Native.Mktuple2
                  U_zero
                  U_zero
                  (FStar.Fin.in_
                   U_zero
                   (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                   x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                  (FStar.Fin.in_
                   U_zero
                   (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                   x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                  (BoxInt 0)
                  (BoxInt 1))
                 (let
                   ((@lb4
                     (FStar.Fin.find
                      U_zero
                      (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                      x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                      Tm_abs_4659c1da4e7a26ab7948a950ff01783f
                      (BoxInt 1))))
                  (ite
                   (is-FStar.Pervasives.Native.Some @lb4)
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    U_zero
                    (FStar.Fin.in_
                     U_zero
                     (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                     x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                    (FStar.Fin.in_
                     U_zero
                     (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                     x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                    (BoxInt 0)
                    (FStar.Pervasives.Native.Some_@v @lb4))
                   (ite
                    (is-FStar.Pervasives.Native.None @lb4)
                    (let
                      ((@lb5
                        (FStar.Fin.pigeonhole
                         (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
                         (FStar.Seq.Base.init
                          U_zero
                          (FStar.Fin.under
                           (Prims.op_Subtraction x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)))
                          x_bb4e1c9af0265270f8e7a5f250f730e2_0
                          Tm_abs_2fb03ad2ceacb702dcb6f28c8da4a016))))
                     (FStar.Pervasives.Native.Mktuple2
                      U_zero
                      U_zero
                      (FStar.Fin.in_
                       U_zero
                       (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                       x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                      (FStar.Fin.in_
                       U_zero
                       (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                       x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                      (Prims.op_Addition (FStar.Pervasives.Native.Mktuple2_@_1 @lb5) (BoxInt 1))
                      (Prims.op_Addition (FStar.Pervasives.Native.Mktuple2_@_2 @lb5) (BoxInt 1))))
                    Tm_unit))))))
              ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    U_zero
                    (FStar.Fin.in_
                     U_zero
                     (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                     x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                    (FStar.Fin.in_
                     U_zero
                     (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                     x_5d5fd0f2e904fba78f4deddbfe99dd25_1)))
                  ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                  (= @x3 @x2))
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (Valid
                  ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                  (ApplyTT @x0 @x3)))
                :qid @query.4)))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(47,3-55,29)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(47,3-55,29)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(47,3-55,29)
         (and
          (implies
           ;; def=FStar.Fin.fst(47,6-47,11); use=FStar.Fin.fst(47,6-47,11)
           (=
            (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
            (BoxBool true))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
           (and
            ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(47,18-47,19)
            (or
             label_4
             ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(47,18-47,19)
             (<
              (BoxInt_proj_0 (BoxInt 0))
              (BoxInt_proj_0
               (FStar.Seq.Base.length
                U_zero
                (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 Prims.int)
                ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Fin.fst(47,3-55,29)
                (= (BoxInt 0) @x2))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
               (and
                ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(47,21-47,22)
                (or
                 label_5
                 ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(47,21-47,22)
                 (<
                  (BoxInt_proj_0 (BoxInt 1))
                  (BoxInt_proj_0
                   (FStar.Seq.Base.length
                    U_zero
                    (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                    x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                (forall ((@x3 Term))
                 (! (implies
                   (and
                    (HasType @x3 Prims.int)
                    ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Fin.fst(47,3-55,29)
                    (= (BoxInt 1) @x3))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                   (forall ((@x4 Term))
                    (! (implies
                      (HasType
                       @x4
                       (FStar.Pervasives.Native.tuple2
                        U_zero
                        U_zero
                        (FStar.Fin.in_
                         U_zero
                         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                        (FStar.Fin.in_
                         U_zero
                         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1)))
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(47,3-55,29)
                      (Valid
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(47,3-55,29)
                       (ApplyTT @x1 @x4)))
                     :qid @query.7)))
                  :qid @query.6))))
              :qid @query.5))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(47,3-55,29)
           (not
            ;; def=FStar.Fin.fst(47,6-47,11); use=FStar.Fin.fst(47,6-47,11)
            (=
             (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(47,3-55,29)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Fin.fst(47,6-55,29); use=FStar.Fin.fst(47,6-55,29)
               (= (Prims.op_Equality Prims.int x_bb4e1c9af0265270f8e7a5f250f730e2_0 (BoxInt 1)) @x2))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
              (and
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(48,27-48,28)
               (or
                label_6
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(48,27-48,28)
                (<
                 (BoxInt_proj_0 (BoxInt 0))
                 (BoxInt_proj_0
                  (FStar.Seq.Base.length
                   U_zero
                   (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                   x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 Prims.int)
                   ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Fin.fst(47,3-55,29)
                   (= (BoxInt 0) @x3))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                      ;; def=FStar.Fin.fst(48,12-48,28); use=FStar.Fin.fst(48,12-48,28)
                      (=
                       (FStar.Seq.Base.index
                        U_zero
                        (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                        x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                        (BoxInt 0))
                       @x4))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                     (and
                      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
                      (forall ((@x5 Term))
                       (! (implies
                         (HasType @x5 (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                         ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fst(49,28-49,29)
                         (or
                          label_7
                          ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fst(49,28-49,29)
                          (Valid
                           ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fst(49,28-49,29)
                           (Prims.hasEq
                            U_zero
                            (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)))))
                        :qid @query.11))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Tm_arrow_adde90392a79396ee4db69159ac1a64e)
                          ;; def=FStar.Fin.fsti(61,34-61,35); use=FStar.Fin.fst(47,3-55,29)
                          (= (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x4) @x5))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                         (and
                          ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(49,36-49,37)
                          (or
                           label_8
                           ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(49,36-49,37)
                           (<
                            (BoxInt_proj_0 (BoxInt 1))
                            (BoxInt_proj_0
                             (FStar.Seq.Base.length
                              U_zero
                              (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                              x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType @x6 Prims.int)
                              ;; def=FStar.Fin.fsti(61,51-61,52); use=FStar.Fin.fst(47,3-55,29)
                              (= (BoxInt 1) @x6))
                             ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(49,11-49,15)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (FStar.Pervasives.Native.option
                                   U_zero
                                   (FStar.Fin.in_
                                    U_zero
                                    (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                    x_5d5fd0f2e904fba78f4deddbfe99dd25_1)))
                                 (let ((@lb8 @x7))
                                  (ite
                                   (is-FStar.Pervasives.Native.None @lb8)
                                   ;; def=FStar.Fin.fsti(65,26-65,95); use=FStar.Fin.fst(49,11-49,15)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (HasType @x9 Tm_refine_84d2c92ea503e0722023db9af50fea54)
                                      ;; def=FStar.Fin.fsti(65,70-65,94); use=FStar.Fin.fst(49,11-49,15)
                                      (=
                                       (Prims.op_Equality
                                        (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                        (FStar.Seq.Base.index
                                         U_zero
                                         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                         @x9)
                                        @x4)
                                       (BoxBool false)))
                                     :qid @query.15))
                                   (ite
                                    (is-FStar.Pervasives.Native.Some @lb8)
                                    ;; def=FStar.Fin.fsti(66,28-66,53); use=FStar.Fin.fst(49,11-49,15)
                                    (and
                                     ;; def=FStar.Fin.fsti(66,28-66,34); use=FStar.Fin.fst(49,11-49,15)
                                     (<=
                                      (BoxInt_proj_0 (BoxInt 1))
                                      (BoxInt_proj_0 (FStar.Pervasives.Native.Some_@v @lb8)))
                                     ;; def=FStar.Fin.fsti(66,38-66,53); use=FStar.Fin.fst(49,11-49,15)
                                     (=
                                      (FStar.Seq.Base.index
                                       U_zero
                                       (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                       x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                       (FStar.Pervasives.Native.Some_@v @lb8))
                                      @x4))
                                    Unreachable)))
                                 ;; def=FStar.Fin.fst(49,11-49,37); use=FStar.Fin.fst(49,11-49,37)
                                 (=
                                  (FStar.Fin.find
                                   U_zero
                                   (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                   x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                   (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x4)
                                   (BoxInt 1))
                                  @x7))
                                ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(47,3-55,29)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Prims.pure_post
                                      U_zero
                                      (FStar.Pervasives.Native.tuple2
                                       U_zero
                                       U_zero
                                       (FStar.Fin.in_
                                        U_zero
                                        (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                        x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                                       (FStar.Fin.in_
                                        U_zero
                                        (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                        x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                    ;; def=Prims.fst(368,4-368,99); use=FStar.Fin.fst(47,3-55,29)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       ;; def=Prims.fst(368,75-368,81); use=FStar.Fin.fst(47,3-55,29)
                                       (Valid
                                        ;; def=Prims.fst(368,75-368,81); use=FStar.Fin.fst(47,3-55,29)
                                        (ApplyTT @x1 @x9))
                                       ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(47,3-55,29)
                                       (Valid
                                        ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(47,3-55,29)
                                        (ApplyTT @x8 @x9)))
                                      :weight 0
                                      :pattern ((ApplyTT @x8 @x9))
                                      :qid @query.17)))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                   (and
                                    (implies
                                     ;; def=FStar.Fin.fst(49,11-49,37); use=FStar.Fin.fst(49,11-49,37)
                                     (and
                                      ;; def=FStar.Fin.fst(49,11-49,37); use=FStar.Fin.fst(49,11-49,37)
                                      (not
                                       ;; def=FStar.Fin.fst(49,11-49,37); use=FStar.Fin.fst(49,11-49,37)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_Some
                                         U_zero
                                         (FStar.Fin.in_
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                                         (FStar.Fin.find
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                          (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x4)
                                          (BoxInt 1)))))
                                      ;; def=FStar.Fin.fst(49,11-49,37); use=FStar.Fin.fst(49,11-49,37)
                                      (not
                                       ;; def=FStar.Fin.fst(49,11-49,37); use=FStar.Fin.fst(49,11-49,37)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_None
                                         U_zero
                                         (FStar.Fin.in_
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                                         (FStar.Fin.find
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                          (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x4)
                                          (BoxInt 1))))))
                                     label_9)
                                    ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(47,3-55,29)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x9
                                         (FStar.Fin.in_
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1))
                                        ;; def=FStar.Fin.fst(49,11-50,13); use=FStar.Fin.fst(49,11-50,13)
                                        (=
                                         (FStar.Fin.find
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                          (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x4)
                                          (BoxInt 1))
                                         (FStar.Pervasives.Native.Some
                                          U_zero
                                          (FStar.Fin.in_
                                           U_zero
                                           (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                           x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                                          @x9)))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                       (and
                                        ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(50,17-50,18)
                                        (or
                                         label_10
                                         ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(50,17-50,18)
                                         (<
                                          (BoxInt_proj_0 (BoxInt 0))
                                          (BoxInt_proj_0
                                           (FStar.Seq.Base.length
                                            U_zero
                                            (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                            x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType @x10 Prims.int)
                                            ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Fin.fst(47,3-55,29)
                                            (= (BoxInt 0) @x10))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                                           (forall ((@x11 Term))
                                            (! (implies
                                              (HasType
                                               @x11
                                               (FStar.Pervasives.Native.tuple2
                                                U_zero
                                                U_zero
                                                (FStar.Fin.in_
                                                 U_zero
                                                 (FStar.Fin.under
                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                 x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                                                (FStar.Fin.in_
                                                 U_zero
                                                 (FStar.Fin.under
                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                 x_5d5fd0f2e904fba78f4deddbfe99dd25_1)))
                                              ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(47,3-55,29)
                                              (Valid
                                               ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(47,3-55,29)
                                               (ApplyTT @x8 @x11)))
                                             :qid @query.20)))
                                          :qid @query.19))))
                                      :qid @query.18))
                                    (implies
                                     ;; def=Prims.fst(355,18-355,39); use=FStar.Fin.fst(47,3-55,29)
                                     (and
                                      ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(47,3-55,29)
                                      (not
                                       ;; def=FStar.Fin.fst(49,11-49,37); use=FStar.Fin.fst(49,11-49,37)
                                       (BoxBool_proj_0
                                        (FStar.Pervasives.Native.uu___is_Some
                                         U_zero
                                         (FStar.Fin.in_
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                                         (FStar.Fin.find
                                          U_zero
                                          (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                          (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x4)
                                          (BoxInt 1)))))
                                      ;; def=FStar.Fin.fst(49,11-51,11); use=FStar.Fin.fst(49,11-51,11)
                                      (=
                                       (FStar.Fin.find
                                        U_zero
                                        (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                        x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                        (Tm_abs_2e08bd0bf524fa64213342fa76edc7be @x4)
                                        (BoxInt 1))
                                       (FStar.Pervasives.Native.None
                                        U_zero
                                        (FStar.Fin.in_
                                         U_zero
                                         (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                     (and
                                      ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (HasType @x9 Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f)
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(52,16-52,26)
                                         (and
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                          (or
                                           label_11
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                           (>=
                                            (BoxInt_proj_0 (Prims.op_Addition @x9 (BoxInt 1)))
                                            (BoxInt_proj_0 (BoxInt 0))))
                                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(52,16-52,26)
                                          (or
                                           label_12
                                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(52,16-52,26)
                                           (<
                                            (BoxInt_proj_0 (Prims.op_Addition @x9 (BoxInt 1)))
                                            (BoxInt_proj_0
                                             (FStar.Seq.Base.length
                                              U_zero
                                              (FStar.Fin.under x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                              x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                          ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(52,16-52,26)
                                          (forall ((@x10 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x10
                                               Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                              ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(52,16-52,26)
                                              (= @x10 (Prims.op_Addition @x9 (BoxInt 1))))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(52,16-52,26)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x11
                                                  (FStar.Fin.under
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                 ;; def=FStar.Fin.fst(53,49-53,68); use=FStar.Fin.fst(52,16-52,26)
                                                 (=
                                                  (FStar.Seq.Base.index
                                                   U_zero
                                                   (FStar.Fin.under
                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                   x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                   (Prims.op_Addition @x9 (BoxInt 1)))
                                                  @x11))
                                                ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                                (forall ((@x12 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x12
                                                     (Prims.pure_post
                                                      U_zero
                                                      (FStar.Fin.under
                                                       (Prims.op_Subtraction
                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                        (BoxInt 1)))))
                                                    ;; def=Prims.fst(368,29-368,90); use=FStar.Fin.fst(52,16-52,26)
                                                    (forall ((@x13 Term))
                                                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(52,16-52,26)
                                                      (Valid
                                                       ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(52,16-52,26)
                                                       (ApplyTT @x12 @x13))
                                                      :pattern ((ApplyTT @x12 @x13))
                                                      :qid @query.25)))
                                                   ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(52,16-52,26)
                                                   (and
                                                    (implies
                                                     (and
                                                      ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(52,16-52,26)
                                                      (= (Prims.op_LessThan @x11 @x4) (BoxBool true))
                                                      ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                      (<
                                                       (BoxInt_proj_0 @x11)
                                                       (BoxInt_proj_0
                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                                                     ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,55-54,56)
                                                     (or
                                                      label_13
                                                      ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                      (<
                                                       (BoxInt_proj_0 @x11)
                                                       (BoxInt_proj_0
                                                        (Prims.op_Subtraction
                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                         (BoxInt 1))))))
                                                    (implies
                                                     ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(52,16-52,26)
                                                     (not
                                                      ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(52,16-52,26)
                                                      (= (Prims.op_LessThan @x11 @x4) (BoxBool true)))
                                                     ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(52,16-52,26)
                                                     (forall ((@x13 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x13 Prims.bool)
                                                         ;; def=FStar.Fin.fst(54,45-54,65); use=FStar.Fin.fst(52,16-52,26)
                                                         (= (Prims.op_LessThan @x11 @x4) @x13))
                                                        ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                        (and
                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                                         (or
                                                          label_14
                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                                          (>=
                                                           (BoxInt_proj_0
                                                            (Prims.op_Subtraction @x11 (BoxInt 1)))
                                                           (BoxInt_proj_0 (BoxInt 0))))
                                                         ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                         (or
                                                          label_15
                                                          ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                          (<
                                                           (BoxInt_proj_0
                                                            (Prims.op_Subtraction @x11 (BoxInt 1)))
                                                           (BoxInt_proj_0
                                                            (Prims.op_Subtraction
                                                             x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                             (BoxInt 1)))))))
                                                       :qid @query.26)))))
                                                  :qid @query.24)))
                                               :qid @query.23)))
                                            :qid @query.22))))
                                        :qid @query.21))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,14-55,29)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType @x9 Tm_arrow_322df144266945126a08594935e7e035)
                                          ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Fin.fst(51,14-55,29)
                                          (= (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x4) @x9))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,14-55,29)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x10
                                              (FStar.Seq.Base.seq
                                               U_zero
                                               (FStar.Fin.under
                                                (Prims.op_Subtraction
                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                 (BoxInt 1)))))
                                             ;; def=FStar.Fin.fsti(58,20-58,21); use=FStar.Fin.fst(51,14-55,29)
                                             (=
                                              (FStar.Seq.Base.init
                                               U_zero
                                               (FStar.Fin.under
                                                (Prims.op_Subtraction
                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                 (BoxInt 1)))
                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                               (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x4))
                                              @x10))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,14-55,29)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType @x11 (Tm_type U_zero))
                                                ;; def=FStar.Pervasives.Native.fst(54,12-54,14); use=FStar.Fin.fst(51,14-55,29)
                                                (=
                                                 (FStar.Fin.in_
                                                  U_zero
                                                  (FStar.Fin.under
                                                   (Prims.op_Subtraction
                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                    (BoxInt 1)))
                                                  (FStar.Seq.Base.init
                                                   U_zero
                                                   (FStar.Fin.under
                                                    (Prims.op_Subtraction
                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                     (BoxInt 1)))
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                   (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x4)))
                                                 @x11))
                                               ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (HasType
                                                   @x12
                                                   Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f)
                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(52,16-52,26)
                                                  (and
                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                                   (or
                                                    label_16
                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                                    (>=
                                                     (BoxInt_proj_0
                                                      (Prims.op_Addition @x12 (BoxInt 1)))
                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(52,16-52,26)
                                                   (or
                                                    label_17
                                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(52,16-52,26)
                                                    (<
                                                     (BoxInt_proj_0
                                                      (Prims.op_Addition @x12 (BoxInt 1)))
                                                     (BoxInt_proj_0
                                                      (FStar.Seq.Base.length
                                                       U_zero
                                                       (FStar.Fin.under
                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                       x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(52,16-52,26)
                                                   (forall ((@x13 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x13
                                                        Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(52,16-52,26)
                                                       (= @x13 (Prims.op_Addition @x12 (BoxInt 1))))
                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(52,16-52,26)
                                                      (forall ((@x14 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x14
                                                           (FStar.Fin.under
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                          ;; def=FStar.Fin.fst(53,49-53,68); use=FStar.Fin.fst(52,16-52,26)
                                                          (=
                                                           (FStar.Seq.Base.index
                                                            U_zero
                                                            (FStar.Fin.under
                                                             x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                            x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                            (Prims.op_Addition @x12 (BoxInt 1)))
                                                           @x14))
                                                         ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                                         (forall ((@x15 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x15
                                                              (Prims.pure_post
                                                               U_zero
                                                               (FStar.Fin.under
                                                                (Prims.op_Subtraction
                                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                 (BoxInt 1)))))
                                                             ;; def=Prims.fst(368,29-368,90); use=FStar.Fin.fst(52,16-52,26)
                                                             (forall ((@x16 Term))
                                                              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(52,16-52,26)
                                                               (Valid
                                                                ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(52,16-52,26)
                                                                (ApplyTT @x15 @x16))
                                                               :pattern ((ApplyTT @x15 @x16))
                                                               :qid @query.34)))
                                                            ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(52,16-52,26)
                                                            (and
                                                             (implies
                                                              (and
                                                               ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(52,16-52,26)
                                                               (=
                                                                (Prims.op_LessThan @x14 @x4)
                                                                (BoxBool true))
                                                               ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                               (<
                                                                (BoxInt_proj_0 @x14)
                                                                (BoxInt_proj_0
                                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                                                              ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,55-54,56)
                                                              (or
                                                               label_18
                                                               ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                               (<
                                                                (BoxInt_proj_0 @x14)
                                                                (BoxInt_proj_0
                                                                 (Prims.op_Subtraction
                                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                  (BoxInt 1))))))
                                                             (implies
                                                              ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(52,16-52,26)
                                                              (not
                                                               ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(52,16-52,26)
                                                               (=
                                                                (Prims.op_LessThan @x14 @x4)
                                                                (BoxBool true)))
                                                              ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(52,16-52,26)
                                                              (forall ((@x16 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType @x16 Prims.bool)
                                                                  ;; def=FStar.Fin.fst(54,45-54,65); use=FStar.Fin.fst(52,16-52,26)
                                                                  (=
                                                                   (Prims.op_LessThan @x14 @x4)
                                                                   @x16))
                                                                 ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                                 (and
                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                                                  (or
                                                                   label_19
                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,16-52,26)
                                                                   (>=
                                                                    (BoxInt_proj_0
                                                                     (Prims.op_Subtraction
                                                                      @x14
                                                                      (BoxInt 1)))
                                                                    (BoxInt_proj_0 (BoxInt 0))))
                                                                  ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                                  (or
                                                                   label_20
                                                                   ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(52,16-52,26)
                                                                   (<
                                                                    (BoxInt_proj_0
                                                                     (Prims.op_Subtraction
                                                                      @x14
                                                                      (BoxInt 1)))
                                                                    (BoxInt_proj_0
                                                                     (Prims.op_Subtraction
                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                      (BoxInt 1)))))))
                                                                :qid @query.35)))))
                                                           :qid @query.33)))
                                                        :qid @query.32)))
                                                     :qid @query.31))))
                                                 :qid @query.30)))
                                              :qid @query.29)))
                                           :qid @query.28)))
                                        :qid @query.27))
                                      ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,43-52,48)
                                      (or
                                       label_21
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(52,43-52,48)
                                       (>=
                                        (BoxInt_proj_0
                                         (Prims.op_Subtraction
                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                          (BoxInt 1)))
                                        (BoxInt_proj_0 (BoxInt 0))))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(47,3-55,29)
                                      (forall ((@x9 Term))
                                       (! (implies
                                         (and
                                          (HasType @x9 Prims.nat)
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(47,3-55,29)
                                          (=
                                           @x9
                                           (Prims.op_Subtraction
                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                            (BoxInt 1))))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                         (and
                                          ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
                                          (forall ((@x10 Term))
                                           (! (implies
                                             (HasType
                                              @x10
                                              Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f)
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(53,44-54,65)
                                             (and
                                              ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(53,63-53,68)
                                              (or
                                               label_22
                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(53,63-53,68)
                                               (>=
                                                (BoxInt_proj_0 (Prims.op_Addition @x10 (BoxInt 1)))
                                                (BoxInt_proj_0 (BoxInt 0))))
                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(53,63-53,68)
                                              (or
                                               label_23
                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(53,63-53,68)
                                               (<
                                                (BoxInt_proj_0 (Prims.op_Addition @x10 (BoxInt 1)))
                                                (BoxInt_proj_0
                                                 (FStar.Seq.Base.length
                                                  U_zero
                                                  (FStar.Fin.under
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                  x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                              ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(53,44-54,65)
                                              (forall ((@x11 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x11
                                                   Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(53,44-54,65)
                                                  (= @x11 (Prims.op_Addition @x10 (BoxInt 1))))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(53,44-54,65)
                                                 (forall ((@x12 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x12
                                                      (FStar.Fin.under
                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                     ;; def=FStar.Fin.fst(53,49-53,68); use=FStar.Fin.fst(53,49-53,68)
                                                     (=
                                                      (FStar.Seq.Base.index
                                                       U_zero
                                                       (FStar.Fin.under
                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                       x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                       (Prims.op_Addition @x10 (BoxInt 1)))
                                                      @x12))
                                                    ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
                                                    (forall ((@x13 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x13
                                                         (Prims.pure_post
                                                          U_zero
                                                          (FStar.Fin.under
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1)))))
                                                        ;; def=Prims.fst(368,29-368,90); use=FStar.Fin.fst(53,44-54,65)
                                                        (forall ((@x14 Term))
                                                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(53,44-54,65)
                                                          (Valid
                                                           ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(53,44-54,65)
                                                           (ApplyTT @x13 @x14))
                                                          :pattern ((ApplyTT @x13 @x14))
                                                          :qid @query.41)))
                                                       ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(53,44-54,65)
                                                       (and
                                                        (implies
                                                         (and
                                                          ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(54,45-54,49)
                                                          (=
                                                           (Prims.op_LessThan @x12 @x4)
                                                           (BoxBool true))
                                                          ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,55-54,56)
                                                          (<
                                                           (BoxInt_proj_0 @x12)
                                                           (BoxInt_proj_0
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                                                         ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,55-54,56)
                                                         (or
                                                          label_24
                                                          ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,55-54,56)
                                                          (<
                                                           (BoxInt_proj_0 @x12)
                                                           (BoxInt_proj_0
                                                            (Prims.op_Subtraction
                                                             x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                             (BoxInt 1))))))
                                                        (implies
                                                         ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(53,44-54,65)
                                                         (not
                                                          ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(54,45-54,49)
                                                          (=
                                                           (Prims.op_LessThan @x12 @x4)
                                                           (BoxBool true)))
                                                         ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(53,44-54,65)
                                                         (forall ((@x14 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x14 Prims.bool)
                                                             ;; def=FStar.Fin.fst(54,45-54,65); use=FStar.Fin.fst(54,45-54,65)
                                                             (= (Prims.op_LessThan @x12 @x4) @x14))
                                                            ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,62-54,65)
                                                            (and
                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(54,62-54,65)
                                                             (or
                                                              label_25
                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(54,62-54,65)
                                                              (>=
                                                               (BoxInt_proj_0
                                                                (Prims.op_Subtraction
                                                                 @x12
                                                                 (BoxInt 1)))
                                                               (BoxInt_proj_0 (BoxInt 0))))
                                                             ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,62-54,65)
                                                             (or
                                                              label_26
                                                              ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(54,62-54,65)
                                                              (<
                                                               (BoxInt_proj_0
                                                                (Prims.op_Subtraction
                                                                 @x12
                                                                 (BoxInt 1)))
                                                               (BoxInt_proj_0
                                                                (Prims.op_Subtraction
                                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                 (BoxInt 1)))))))
                                                           :qid @query.42)))))
                                                      :qid @query.40)))
                                                   :qid @query.39)))
                                                :qid @query.38))))
                                            :qid @query.37))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                                          (forall ((@x10 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x10
                                               Tm_arrow_322df144266945126a08594935e7e035)
                                              ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Fin.fst(47,3-55,29)
                                              (= (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x4) @x10))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                                             (forall ((@x11 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x11
                                                  (FStar.Seq.Base.seq
                                                   U_zero
                                                   (FStar.Fin.under
                                                    (Prims.op_Subtraction
                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                     (BoxInt 1)))))
                                                 ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
                                                 (=
                                                  (FStar.Seq.Base.init
                                                   U_zero
                                                   (FStar.Fin.under
                                                    (Prims.op_Subtraction
                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                     (BoxInt 1)))
                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                   (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x4))
                                                  @x11))
                                                ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                                (and
                                                 ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(52,27-54,67)
                                                 (or
                                                  label_27
                                                  ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(52,27-54,67)
                                                  (Valid
                                                   ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(52,27-54,67)
                                                   (Prims.precedes
                                                    U_zero
                                                    U_zero
                                                    Prims.nat
                                                    Prims.nat
                                                    (Prims.op_Subtraction
                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                     (BoxInt 1))
                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                                                 ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(47,3-55,29)
                                                 (forall ((@x12 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x12
                                                      Tm_refine_8de4f19e7f3690bf2265bafd8841c613)
                                                     ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(47,3-55,29)
                                                     (=
                                                      @x12
                                                      (FStar.Seq.Base.init
                                                       U_zero
                                                       (FStar.Fin.under
                                                        (Prims.op_Subtraction
                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                         (BoxInt 1)))
                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                       (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x4)))
                                                     ;; def=FStar.Fin.fsti(72,26-72,27); use=FStar.Fin.fst(47,3-55,29)
                                                     (=
                                                      (FStar.Seq.Base.init
                                                       U_zero
                                                       (FStar.Fin.under
                                                        (Prims.op_Subtraction
                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                         (BoxInt 1)))
                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                       (Tm_abs_730782d09fac4e28fe43b74cdc185bad @x4))
                                                      @x12))
                                                    ;; def=Prims.fst(409,29-409,97); use=FStar.Fin.fst(52,16-52,26)
                                                    (and
                                                     ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fst(52,16-52,26)
                                                     (or
                                                      label_28
                                                      ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fst(52,16-52,26)
                                                      (>
                                                       (BoxInt_proj_0
                                                        (FStar.Seq.Base.length
                                                         U_zero
                                                         (FStar.Fin.under
                                                          (Prims.op_Subtraction
                                                           x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                           (BoxInt 1)))
                                                         (FStar.Seq.Base.init
                                                          U_zero
                                                          (FStar.Fin.under
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1)))
                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                          (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                           @x4))))
                                                       (BoxInt_proj_0
                                                        (Prims.op_Subtraction
                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                         (BoxInt 1)))))
                                                     ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(52,16-52,26)
                                                     (forall ((@x13 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x13
                                                          (FStar.Pervasives.Native.tuple2
                                                           U_zero
                                                           U_zero
                                                           (FStar.Fin.in_
                                                            U_zero
                                                            (FStar.Fin.under
                                                             (Prims.op_Subtraction
                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                              (BoxInt 1)))
                                                            (FStar.Seq.Base.init
                                                             U_zero
                                                             (FStar.Fin.under
                                                              (Prims.op_Subtraction
                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                               (BoxInt 1)))
                                                             x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                             (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                              @x4)))
                                                           (FStar.Fin.in_
                                                            U_zero
                                                            (FStar.Fin.under
                                                             (Prims.op_Subtraction
                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                              (BoxInt 1)))
                                                            (FStar.Seq.Base.init
                                                             U_zero
                                                             (FStar.Fin.under
                                                              (Prims.op_Subtraction
                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                               (BoxInt 1)))
                                                             x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                             (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                              @x4)))))
                                                         (let ((@lb14 @x13))
                                                          ;; def=FStar.Fin.fsti(75,32-75,70); use=FStar.Fin.fst(52,16-52,26)
                                                          (and
                                                           ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fst(52,16-52,26)
                                                           (<
                                                            (BoxInt_proj_0
                                                             (FStar.Pervasives.Native.Mktuple2_@_1
                                                              @lb14))
                                                            (BoxInt_proj_0
                                                             (FStar.Pervasives.Native.Mktuple2_@_2
                                                              @lb14)))
                                                           ;; def=FStar.Fin.fsti(75,43-75,70); use=FStar.Fin.fst(52,16-52,26)
                                                           (=
                                                            (FStar.Seq.Base.index
                                                             U_zero
                                                             (FStar.Fin.under
                                                              (Prims.op_Subtraction
                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                               (BoxInt 1)))
                                                             (FStar.Seq.Base.init
                                                              U_zero
                                                              (FStar.Fin.under
                                                               (Prims.op_Subtraction
                                                                x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                (BoxInt 1)))
                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                              (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                               @x4))
                                                             (FStar.Pervasives.Native.Mktuple2_@_1
                                                              @lb14))
                                                            (FStar.Seq.Base.index
                                                             U_zero
                                                             (FStar.Fin.under
                                                              (Prims.op_Subtraction
                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                               (BoxInt 1)))
                                                             (FStar.Seq.Base.init
                                                              U_zero
                                                              (FStar.Fin.under
                                                               (Prims.op_Subtraction
                                                                x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                (BoxInt 1)))
                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                              (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                               @x4))
                                                             (FStar.Pervasives.Native.Mktuple2_@_2
                                                              @lb14)))))
                                                         ;; def=FStar.Fin.fst(51,20-54,67); use=FStar.Fin.fst(51,20-54,67)
                                                         (=
                                                          (FStar.Fin.pigeonhole
                                                           (Prims.op_Subtraction
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (BoxInt 1))
                                                           (FStar.Seq.Base.init
                                                            U_zero
                                                            (FStar.Fin.under
                                                             (Prims.op_Subtraction
                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                              (BoxInt 1)))
                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                            (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                             @x4)))
                                                          @x13))
                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                                        (and
                                                         ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                                         (forall ((@x14 Term))
                                                          (! (implies
                                                            (HasType
                                                             @x14
                                                             Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f)
                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(51,20-51,25)
                                                            (and
                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                             (or
                                                              label_29
                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                              (>=
                                                               (BoxInt_proj_0
                                                                (Prims.op_Addition @x14 (BoxInt 1)))
                                                               (BoxInt_proj_0 (BoxInt 0))))
                                                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                             (or
                                                              label_30
                                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                              (<
                                                               (BoxInt_proj_0
                                                                (Prims.op_Addition @x14 (BoxInt 1)))
                                                               (BoxInt_proj_0
                                                                (FStar.Seq.Base.length
                                                                 U_zero
                                                                 (FStar.Fin.under
                                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                 x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                             ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                             (forall ((@x15 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x15
                                                                  Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                 (=
                                                                  @x15
                                                                  (Prims.op_Addition @x14 (BoxInt 1))))
                                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                (forall ((@x16 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x16
                                                                     (FStar.Fin.under
                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                    ;; def=FStar.Fin.fst(46,39-53,68); use=FStar.Fin.fst(51,20-51,25)
                                                                    (=
                                                                     (FStar.Seq.Base.index
                                                                      U_zero
                                                                      (FStar.Fin.under
                                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                      x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                      (Prims.op_Addition
                                                                       @x14
                                                                       (BoxInt 1)))
                                                                     @x16))
                                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                   (forall ((@x17 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x17
                                                                        (FStar.Fin.under
                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                       (=
                                                                        @x17
                                                                        (FStar.Seq.Base.index
                                                                         U_zero
                                                                         (FStar.Fin.under
                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                         (Prims.op_Addition
                                                                          @x14
                                                                          (BoxInt 1))))
                                                                       ;; def=FStar.Fin.fst(51,20-51,25); use=FStar.Fin.fst(51,20-51,25)
                                                                       (=
                                                                        (FStar.Seq.Base.index
                                                                         U_zero
                                                                         (FStar.Fin.under
                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                         (Prims.op_Addition
                                                                          @x14
                                                                          (BoxInt 1)))
                                                                        @x17))
                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                      (forall ((@x18 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType @x18 Prims.bool)
                                                                          ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(51,20-51,25)
                                                                          (=
                                                                           (Prims.op_LessThan
                                                                            (FStar.Seq.Base.index
                                                                             U_zero
                                                                             (FStar.Fin.under
                                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                             x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                             (Prims.op_Addition
                                                                              @x14
                                                                              (BoxInt 1)))
                                                                            @x4)
                                                                           @x18))
                                                                         ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                                                         (forall ((@x19 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x19
                                                                              (Prims.pure_post
                                                                               U_zero
                                                                               (FStar.Fin.under
                                                                                (Prims.op_Subtraction
                                                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                                 (BoxInt 1)))))
                                                                             ;; def=Prims.fst(368,29-368,90); use=FStar.Fin.fst(51,20-51,25)
                                                                             (forall ((@x20 Term))
                                                                              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(51,20-51,25)
                                                                               (Valid
                                                                                ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(51,20-51,25)
                                                                                (ApplyTT @x19 @x20))
                                                                               :pattern
                                                                                ((ApplyTT @x19 @x20))
                                                                               :qid @query.53)))
                                                                            ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(51,20-51,25)
                                                                            (and
                                                                             (implies
                                                                              ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(51,20-51,25)
                                                                              (=
                                                                               (Prims.op_LessThan
                                                                                (FStar.Seq.Base.index
                                                                                 U_zero
                                                                                 (FStar.Fin.under
                                                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                 x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                 (Prims.op_Addition
                                                                                  @x14
                                                                                  (BoxInt 1)))
                                                                                @x4)
                                                                               (BoxBool true))
                                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(51,20-51,25)
                                                                              (and
                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                               (or
                                                                                label_31
                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                (>=
                                                                                 (BoxInt_proj_0
                                                                                  (Prims.op_Addition
                                                                                   @x14
                                                                                   (BoxInt 1)))
                                                                                 (BoxInt_proj_0
                                                                                  (BoxInt 0))))
                                                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                               (or
                                                                                label_32
                                                                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                                (<
                                                                                 (BoxInt_proj_0
                                                                                  (Prims.op_Addition
                                                                                   @x14
                                                                                   (BoxInt 1)))
                                                                                 (BoxInt_proj_0
                                                                                  (FStar.Seq.Base.length
                                                                                   U_zero
                                                                                   (FStar.Fin.under
                                                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                   x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                                               ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                               (forall ((@x20 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x20
                                                                                    Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                                                   ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                                   (=
                                                                                    @x20
                                                                                    (Prims.op_Addition
                                                                                     @x14
                                                                                     (BoxInt 1))))
                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (forall
                                                                                    ((@x21 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x21
                                                                                       (FStar.Fin.under
                                                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                                      ;; def=FStar.Fin.fst(52,36-53,68); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (=
                                                                                       (FStar.Seq.Base.index
                                                                                        U_zero
                                                                                        (FStar.Fin.under
                                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                        x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                        (Prims.op_Addition
                                                                                         @x14
                                                                                         (BoxInt 1)))
                                                                                       @x21)
                                                                                      ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (<
                                                                                       (BoxInt_proj_0
                                                                                        (FStar.Seq.Base.index
                                                                                         U_zero
                                                                                         (FStar.Fin.under
                                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                         (Prims.op_Addition
                                                                                          @x14
                                                                                          (BoxInt 1))))
                                                                                       (BoxInt_proj_0
                                                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                                                                                     ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                     (or
                                                                                      label_33
                                                                                      ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (<
                                                                                       (BoxInt_proj_0
                                                                                        (FStar.Seq.Base.index
                                                                                         U_zero
                                                                                         (FStar.Fin.under
                                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                         (Prims.op_Addition
                                                                                          @x14
                                                                                          (BoxInt 1))))
                                                                                       (BoxInt_proj_0
                                                                                        (Prims.op_Subtraction
                                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                                         (BoxInt 1))))))
                                                                                    :qid @query.55)))
                                                                                 :qid @query.54))))
                                                                             (implies
                                                                              ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(51,20-51,25)
                                                                              (not
                                                                               ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(51,20-51,25)
                                                                               (=
                                                                                (Prims.op_LessThan
                                                                                 (FStar.Seq.Base.index
                                                                                  U_zero
                                                                                  (FStar.Fin.under
                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                  x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                  (Prims.op_Addition
                                                                                   @x14
                                                                                   (BoxInt 1)))
                                                                                 @x4)
                                                                                (BoxBool true)))
                                                                              ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(51,20-51,25)
                                                                              (forall ((@x20 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x20
                                                                                   Prims.bool)
                                                                                  ;; def=FStar.Fin.fst(54,45-54,65); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (=
                                                                                   (Prims.op_LessThan
                                                                                    (FStar.Seq.Base.index
                                                                                     U_zero
                                                                                     (FStar.Fin.under
                                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                     x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                     (Prims.op_Addition
                                                                                      @x14
                                                                                      (BoxInt 1)))
                                                                                    @x4)
                                                                                   @x20))
                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(51,20-51,25)
                                                                                 (and
                                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (or
                                                                                   label_34
                                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                   (>=
                                                                                    (BoxInt_proj_0
                                                                                     (Prims.op_Addition
                                                                                      @x14
                                                                                      (BoxInt 1)))
                                                                                    (BoxInt_proj_0
                                                                                     (BoxInt 0))))
                                                                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (or
                                                                                   label_35
                                                                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                                   (<
                                                                                    (BoxInt_proj_0
                                                                                     (Prims.op_Addition
                                                                                      @x14
                                                                                      (BoxInt 1)))
                                                                                    (BoxInt_proj_0
                                                                                     (FStar.Seq.Base.length
                                                                                      U_zero
                                                                                      (FStar.Fin.under
                                                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                      x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                                                  ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (forall
                                                                                    ((@x21 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x21
                                                                                       Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                                                      ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (=
                                                                                       @x21
                                                                                       (Prims.op_Addition
                                                                                        @x14
                                                                                        (BoxInt 1))))
                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                                     (forall
                                                                                       ((@x22 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x22
                                                                                          (FStar.Fin.under
                                                                                           x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                                         ;; def=FStar.Fin.fst(46,39-53,68); use=FStar.Fin.fst(51,20-51,25)
                                                                                         (=
                                                                                          (FStar.Seq.Base.index
                                                                                           U_zero
                                                                                           (FStar.Fin.under
                                                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                           x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                           (Prims.op_Addition
                                                                                            @x14
                                                                                            (BoxInt
                                                                                             1)))
                                                                                          @x22))
                                                                                        ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                                        (forall
                                                                                          ((@x23
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x23
                                                                                             (FStar.Fin.under
                                                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                                            ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                                            (=
                                                                                             @x23
                                                                                             (FStar.Seq.Base.index
                                                                                              U_zero
                                                                                              (FStar.Fin.under
                                                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                              x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                              (Prims.op_Addition
                                                                                               @x14
                                                                                               (BoxInt
                                                                                                1))))
                                                                                            ;; def=FStar.Fin.fst(51,20-51,25); use=FStar.Fin.fst(51,20-51,25)
                                                                                            (=
                                                                                             (FStar.Seq.Base.index
                                                                                              U_zero
                                                                                              (FStar.Fin.under
                                                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                              x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                              (Prims.op_Addition
                                                                                               @x14
                                                                                               (BoxInt
                                                                                                1)))
                                                                                             @x23))
                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                                           (forall
                                                                                             ((@x24
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x24
                                                                                                Prims.int)
                                                                                               ;; def=FStar.Fin.fst(52,36-54,65); use=FStar.Fin.fst(51,20-51,25)
                                                                                               (=
                                                                                                (Prims.op_Subtraction
                                                                                                 (FStar.Seq.Base.index
                                                                                                  U_zero
                                                                                                  (FStar.Fin.under
                                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                                  x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                                  (Prims.op_Addition
                                                                                                   @x14
                                                                                                   (BoxInt
                                                                                                    1)))
                                                                                                 (BoxInt
                                                                                                  1))
                                                                                                @x24))
                                                                                              ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                              (and
                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                               (or
                                                                                                label_36
                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                                (>=
                                                                                                 (BoxInt_proj_0
                                                                                                  (Prims.op_Subtraction
                                                                                                   (FStar.Seq.Base.index
                                                                                                    U_zero
                                                                                                    (FStar.Fin.under
                                                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                                    x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                                    (Prims.op_Addition
                                                                                                     @x14
                                                                                                     (BoxInt
                                                                                                      1)))
                                                                                                   (BoxInt
                                                                                                    1)))
                                                                                                 (BoxInt_proj_0
                                                                                                  (BoxInt
                                                                                                   0))))
                                                                                               ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                               (or
                                                                                                label_37
                                                                                                ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                                (<
                                                                                                 (BoxInt_proj_0
                                                                                                  (Prims.op_Subtraction
                                                                                                   (FStar.Seq.Base.index
                                                                                                    U_zero
                                                                                                    (FStar.Fin.under
                                                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                                    x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                                    (Prims.op_Addition
                                                                                                     @x14
                                                                                                     (BoxInt
                                                                                                      1)))
                                                                                                   (BoxInt
                                                                                                    1)))
                                                                                                 (BoxInt_proj_0
                                                                                                  (Prims.op_Subtraction
                                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                                                   (BoxInt
                                                                                                    1)))))))
                                                                                             :qid
                                                                                              @query.60)))
                                                                                          :qid
                                                                                           @query.59)))
                                                                                       :qid
                                                                                        @query.58)))
                                                                                    :qid @query.57))))
                                                                                :qid @query.56)))))
                                                                           :qid @query.52)))
                                                                        :qid @query.51)))
                                                                     :qid @query.50)))
                                                                  :qid @query.49)))
                                                               :qid @query.48))))
                                                           :qid @query.47))
                                                         ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                                         (forall ((@x14 Term))
                                                          (! (implies
                                                            (HasType
                                                             @x14
                                                             Tm_refine_dbafcf6ee852392ba6d4465af96e1a6f)
                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(51,20-51,25)
                                                            (and
                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                             (or
                                                              label_38
                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                              (>=
                                                               (BoxInt_proj_0
                                                                (Prims.op_Addition @x14 (BoxInt 1)))
                                                               (BoxInt_proj_0 (BoxInt 0))))
                                                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                             (or
                                                              label_39
                                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                              (<
                                                               (BoxInt_proj_0
                                                                (Prims.op_Addition @x14 (BoxInt 1)))
                                                               (BoxInt_proj_0
                                                                (FStar.Seq.Base.length
                                                                 U_zero
                                                                 (FStar.Fin.under
                                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                 x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                             ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                             (forall ((@x15 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x15
                                                                  Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                 (=
                                                                  @x15
                                                                  (Prims.op_Addition @x14 (BoxInt 1))))
                                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                (forall ((@x16 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x16
                                                                     (FStar.Fin.under
                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                    ;; def=FStar.Fin.fst(46,39-53,68); use=FStar.Fin.fst(51,20-51,25)
                                                                    (=
                                                                     (FStar.Seq.Base.index
                                                                      U_zero
                                                                      (FStar.Fin.under
                                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                      x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                      (Prims.op_Addition
                                                                       @x14
                                                                       (BoxInt 1)))
                                                                     @x16))
                                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                   (forall ((@x17 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x17
                                                                        (FStar.Fin.under
                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                       (=
                                                                        @x17
                                                                        (FStar.Seq.Base.index
                                                                         U_zero
                                                                         (FStar.Fin.under
                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                         (Prims.op_Addition
                                                                          @x14
                                                                          (BoxInt 1))))
                                                                       ;; def=FStar.Fin.fst(51,20-51,25); use=FStar.Fin.fst(51,20-51,25)
                                                                       (=
                                                                        (FStar.Seq.Base.index
                                                                         U_zero
                                                                         (FStar.Fin.under
                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                         (Prims.op_Addition
                                                                          @x14
                                                                          (BoxInt 1)))
                                                                        @x17))
                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                      (forall ((@x18 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType @x18 Prims.bool)
                                                                          ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(51,20-51,25)
                                                                          (=
                                                                           (Prims.op_LessThan
                                                                            (FStar.Seq.Base.index
                                                                             U_zero
                                                                             (FStar.Fin.under
                                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                             x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                             (Prims.op_Addition
                                                                              @x14
                                                                              (BoxInt 1)))
                                                                            @x4)
                                                                           @x18))
                                                                         ;; def=FStar.Fin.fst(51,14-55,29); use=FStar.Fin.fst(51,14-55,29)
                                                                         (forall ((@x19 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x19
                                                                              (Prims.pure_post
                                                                               U_zero
                                                                               (FStar.Fin.under
                                                                                (Prims.op_Subtraction
                                                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                                 (BoxInt 1)))))
                                                                             ;; def=Prims.fst(368,29-368,90); use=FStar.Fin.fst(51,20-51,25)
                                                                             (forall ((@x20 Term))
                                                                              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(51,20-51,25)
                                                                               (Valid
                                                                                ;; def=Prims.fst(368,86-368,89); use=FStar.Fin.fst(51,20-51,25)
                                                                                (ApplyTT @x19 @x20))
                                                                               :pattern
                                                                                ((ApplyTT @x19 @x20))
                                                                               :qid @query.67)))
                                                                            ;; def=Prims.fst(355,2-355,39); use=FStar.Fin.fst(51,20-51,25)
                                                                            (and
                                                                             (implies
                                                                              ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(51,20-51,25)
                                                                              (=
                                                                               (Prims.op_LessThan
                                                                                (FStar.Seq.Base.index
                                                                                 U_zero
                                                                                 (FStar.Fin.under
                                                                                  x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                 x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                 (Prims.op_Addition
                                                                                  @x14
                                                                                  (BoxInt 1)))
                                                                                @x4)
                                                                               (BoxBool true))
                                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(51,20-51,25)
                                                                              (and
                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                               (or
                                                                                label_40
                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                (>=
                                                                                 (BoxInt_proj_0
                                                                                  (Prims.op_Addition
                                                                                   @x14
                                                                                   (BoxInt 1)))
                                                                                 (BoxInt_proj_0
                                                                                  (BoxInt 0))))
                                                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                               (or
                                                                                label_41
                                                                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                                (<
                                                                                 (BoxInt_proj_0
                                                                                  (Prims.op_Addition
                                                                                   @x14
                                                                                   (BoxInt 1)))
                                                                                 (BoxInt_proj_0
                                                                                  (FStar.Seq.Base.length
                                                                                   U_zero
                                                                                   (FStar.Fin.under
                                                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                   x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                                               ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                               (forall ((@x20 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x20
                                                                                    Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                                                   ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                                   (=
                                                                                    @x20
                                                                                    (Prims.op_Addition
                                                                                     @x14
                                                                                     (BoxInt 1))))
                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (forall
                                                                                    ((@x21 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x21
                                                                                       (FStar.Fin.under
                                                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                                      ;; def=FStar.Fin.fst(52,36-53,68); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (=
                                                                                       (FStar.Seq.Base.index
                                                                                        U_zero
                                                                                        (FStar.Fin.under
                                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                        x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                        (Prims.op_Addition
                                                                                         @x14
                                                                                         (BoxInt 1)))
                                                                                       @x21)
                                                                                      ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (<
                                                                                       (BoxInt_proj_0
                                                                                        (FStar.Seq.Base.index
                                                                                         U_zero
                                                                                         (FStar.Fin.under
                                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                         (Prims.op_Addition
                                                                                          @x14
                                                                                          (BoxInt 1))))
                                                                                       (BoxInt_proj_0
                                                                                        x_bb4e1c9af0265270f8e7a5f250f730e2_0)))
                                                                                     ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                     (or
                                                                                      label_42
                                                                                      ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (<
                                                                                       (BoxInt_proj_0
                                                                                        (FStar.Seq.Base.index
                                                                                         U_zero
                                                                                         (FStar.Fin.under
                                                                                          x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                         x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                         (Prims.op_Addition
                                                                                          @x14
                                                                                          (BoxInt 1))))
                                                                                       (BoxInt_proj_0
                                                                                        (Prims.op_Subtraction
                                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                                         (BoxInt 1))))))
                                                                                    :qid @query.69)))
                                                                                 :qid @query.68))))
                                                                             (implies
                                                                              ;; def=Prims.fst(355,19-355,21); use=FStar.Fin.fst(51,20-51,25)
                                                                              (not
                                                                               ;; def=FStar.Fin.fst(54,45-54,49); use=FStar.Fin.fst(51,20-51,25)
                                                                               (=
                                                                                (Prims.op_LessThan
                                                                                 (FStar.Seq.Base.index
                                                                                  U_zero
                                                                                  (FStar.Fin.under
                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                  x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                  (Prims.op_Addition
                                                                                   @x14
                                                                                   (BoxInt 1)))
                                                                                 @x4)
                                                                                (BoxBool true)))
                                                                              ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(51,20-51,25)
                                                                              (forall ((@x20 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x20
                                                                                   Prims.bool)
                                                                                  ;; def=FStar.Fin.fst(54,45-54,65); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (=
                                                                                   (Prims.op_LessThan
                                                                                    (FStar.Seq.Base.index
                                                                                     U_zero
                                                                                     (FStar.Fin.under
                                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                     x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                     (Prims.op_Addition
                                                                                      @x14
                                                                                      (BoxInt 1)))
                                                                                    @x4)
                                                                                   @x20))
                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(51,20-51,25)
                                                                                 (and
                                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (or
                                                                                   label_43
                                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                   (>=
                                                                                    (BoxInt_proj_0
                                                                                     (Prims.op_Addition
                                                                                      @x14
                                                                                      (BoxInt 1)))
                                                                                    (BoxInt_proj_0
                                                                                     (BoxInt 0))))
                                                                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (or
                                                                                   label_44
                                                                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(51,20-51,25)
                                                                                   (<
                                                                                    (BoxInt_proj_0
                                                                                     (Prims.op_Addition
                                                                                      @x14
                                                                                      (BoxInt 1)))
                                                                                    (BoxInt_proj_0
                                                                                     (FStar.Seq.Base.length
                                                                                      U_zero
                                                                                      (FStar.Fin.under
                                                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                      x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                                                  ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                                  (forall
                                                                                    ((@x21 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x21
                                                                                       Tm_refine_3eb8a1a531ec35bfe0985a0107cbf308)
                                                                                      ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                                      (=
                                                                                       @x21
                                                                                       (Prims.op_Addition
                                                                                        @x14
                                                                                        (BoxInt 1))))
                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                                     (forall
                                                                                       ((@x22 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x22
                                                                                          (FStar.Fin.under
                                                                                           x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                                         ;; def=FStar.Fin.fst(46,39-53,68); use=FStar.Fin.fst(51,20-51,25)
                                                                                         (=
                                                                                          (FStar.Seq.Base.index
                                                                                           U_zero
                                                                                           (FStar.Fin.under
                                                                                            x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                           x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                           (Prims.op_Addition
                                                                                            @x14
                                                                                            (BoxInt
                                                                                             1)))
                                                                                          @x22))
                                                                                        ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(51,20-51,25)
                                                                                        (forall
                                                                                          ((@x23
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x23
                                                                                             (FStar.Fin.under
                                                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0))
                                                                                            ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(51,20-51,25)
                                                                                            (=
                                                                                             @x23
                                                                                             (FStar.Seq.Base.index
                                                                                              U_zero
                                                                                              (FStar.Fin.under
                                                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                              x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                              (Prims.op_Addition
                                                                                               @x14
                                                                                               (BoxInt
                                                                                                1))))
                                                                                            ;; def=FStar.Fin.fst(51,20-51,25); use=FStar.Fin.fst(51,20-51,25)
                                                                                            (=
                                                                                             (FStar.Seq.Base.index
                                                                                              U_zero
                                                                                              (FStar.Fin.under
                                                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                              x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                              (Prims.op_Addition
                                                                                               @x14
                                                                                               (BoxInt
                                                                                                1)))
                                                                                             @x23))
                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(51,20-51,25)
                                                                                           (forall
                                                                                             ((@x24
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x24
                                                                                                Prims.int)
                                                                                               ;; def=FStar.Fin.fst(52,36-54,65); use=FStar.Fin.fst(51,20-51,25)
                                                                                               (=
                                                                                                (Prims.op_Subtraction
                                                                                                 (FStar.Seq.Base.index
                                                                                                  U_zero
                                                                                                  (FStar.Fin.under
                                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                                  x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                                  (Prims.op_Addition
                                                                                                   @x14
                                                                                                   (BoxInt
                                                                                                    1)))
                                                                                                 (BoxInt
                                                                                                  1))
                                                                                                @x24))
                                                                                              ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                              (and
                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                               (or
                                                                                                label_45
                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(51,20-51,25)
                                                                                                (>=
                                                                                                 (BoxInt_proj_0
                                                                                                  (Prims.op_Subtraction
                                                                                                   (FStar.Seq.Base.index
                                                                                                    U_zero
                                                                                                    (FStar.Fin.under
                                                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                                    x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                                    (Prims.op_Addition
                                                                                                     @x14
                                                                                                     (BoxInt
                                                                                                      1)))
                                                                                                   (BoxInt
                                                                                                    1)))
                                                                                                 (BoxInt_proj_0
                                                                                                  (BoxInt
                                                                                                   0))))
                                                                                               ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                               (or
                                                                                                label_46
                                                                                                ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fst(51,20-51,25)
                                                                                                (<
                                                                                                 (BoxInt_proj_0
                                                                                                  (Prims.op_Subtraction
                                                                                                   (FStar.Seq.Base.index
                                                                                                    U_zero
                                                                                                    (FStar.Fin.under
                                                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                                                    x_5d5fd0f2e904fba78f4deddbfe99dd25_1
                                                                                                    (Prims.op_Addition
                                                                                                     @x14
                                                                                                     (BoxInt
                                                                                                      1)))
                                                                                                   (BoxInt
                                                                                                    1)))
                                                                                                 (BoxInt_proj_0
                                                                                                  (Prims.op_Subtraction
                                                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                                                   (BoxInt
                                                                                                    1)))))))
                                                                                             :qid
                                                                                              @query.74)))
                                                                                          :qid
                                                                                           @query.73)))
                                                                                       :qid
                                                                                        @query.72)))
                                                                                    :qid @query.71))))
                                                                                :qid @query.70)))))
                                                                           :qid @query.66)))
                                                                        :qid @query.65)))
                                                                     :qid @query.64)))
                                                                  :qid @query.63)))
                                                               :qid @query.62))))
                                                           :qid @query.61))
                                                         ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(47,3-55,29)
                                                         (forall ((@x14 Term))
                                                          (! (implies
                                                            (HasType
                                                             @x14
                                                             (FStar.Fin.in_
                                                              U_zero
                                                              (FStar.Fin.under
                                                               (Prims.op_Subtraction
                                                                x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                (BoxInt 1)))
                                                              (FStar.Seq.Base.init
                                                               U_zero
                                                               (FStar.Fin.under
                                                                (Prims.op_Subtraction
                                                                 x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                 (BoxInt 1)))
                                                               x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                               (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                                @x4))))
                                                            ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(47,3-55,29)
                                                            (forall ((@x15 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x15
                                                                 (FStar.Fin.in_
                                                                  U_zero
                                                                  (FStar.Fin.under
                                                                   (Prims.op_Subtraction
                                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                    (BoxInt 1)))
                                                                  (FStar.Seq.Base.init
                                                                   U_zero
                                                                   (FStar.Fin.under
                                                                    (Prims.op_Subtraction
                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                     (BoxInt 1)))
                                                                   x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                   (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                                    @x4))))
                                                                ;; def=FStar.Fin.fst(51,20-51,25); use=FStar.Fin.fst(51,20-51,25)
                                                                (=
                                                                 @x13
                                                                 (FStar.Pervasives.Native.Mktuple2
                                                                  U_zero
                                                                  U_zero
                                                                  (FStar.Fin.in_
                                                                   U_zero
                                                                   (FStar.Fin.under
                                                                    (Prims.op_Subtraction
                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                     (BoxInt 1)))
                                                                   (FStar.Seq.Base.init
                                                                    U_zero
                                                                    (FStar.Fin.under
                                                                     (Prims.op_Subtraction
                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                      (BoxInt 1)))
                                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                    (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                                     @x4)))
                                                                  (FStar.Fin.in_
                                                                   U_zero
                                                                   (FStar.Fin.under
                                                                    (Prims.op_Subtraction
                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                     (BoxInt 1)))
                                                                   (FStar.Seq.Base.init
                                                                    U_zero
                                                                    (FStar.Fin.under
                                                                     (Prims.op_Subtraction
                                                                      x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                      (BoxInt 1)))
                                                                    x_bb4e1c9af0265270f8e7a5f250f730e2_0
                                                                    (Tm_abs_730782d09fac4e28fe43b74cdc185bad
                                                                     @x4)))
                                                                  @x14
                                                                  @x15)))
                                                               ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                                               (and
                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(55,18-55,22)
                                                                (or
                                                                 label_47
                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(55,18-55,22)
                                                                 (>=
                                                                  (BoxInt_proj_0
                                                                   (Prims.op_Addition
                                                                    @x14
                                                                    (BoxInt 1)))
                                                                  (BoxInt_proj_0 (BoxInt 0))))
                                                                ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(55,18-55,22)
                                                                (or
                                                                 label_48
                                                                 ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(55,18-55,22)
                                                                 (<
                                                                  (BoxInt_proj_0
                                                                   (Prims.op_Addition
                                                                    @x14
                                                                    (BoxInt 1)))
                                                                  (BoxInt_proj_0
                                                                   (FStar.Seq.Base.length
                                                                    U_zero
                                                                    (FStar.Fin.under
                                                                     x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                    x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                                ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(47,3-55,29)
                                                                (forall ((@x16 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x16
                                                                     (FStar.Fin.in_
                                                                      U_zero
                                                                      (FStar.Fin.under
                                                                       x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                      x_5d5fd0f2e904fba78f4deddbfe99dd25_1))
                                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(47,3-55,29)
                                                                    (=
                                                                     @x16
                                                                     (Prims.op_Addition
                                                                      @x14
                                                                      (BoxInt 1))))
                                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(47,3-55,29)
                                                                   (and
                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(55,24-55,28)
                                                                    (or
                                                                     label_49
                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(55,24-55,28)
                                                                     (>=
                                                                      (BoxInt_proj_0
                                                                       (Prims.op_Addition
                                                                        @x15
                                                                        (BoxInt 1)))
                                                                      (BoxInt_proj_0 (BoxInt 0))))
                                                                    ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(55,24-55,28)
                                                                    (or
                                                                     label_50
                                                                     ;; def=FStar.Fin.fsti(58,41-58,55); use=FStar.Fin.fst(55,24-55,28)
                                                                     (<
                                                                      (BoxInt_proj_0
                                                                       (Prims.op_Addition
                                                                        @x15
                                                                        (BoxInt 1)))
                                                                      (BoxInt_proj_0
                                                                       (FStar.Seq.Base.length
                                                                        U_zero
                                                                        (FStar.Fin.under
                                                                         x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                        x_5d5fd0f2e904fba78f4deddbfe99dd25_1))))
                                                                    ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(47,3-55,29)
                                                                    (forall ((@x17 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x17
                                                                         (FStar.Fin.in_
                                                                          U_zero
                                                                          (FStar.Fin.under
                                                                           x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                          x_5d5fd0f2e904fba78f4deddbfe99dd25_1))
                                                                        ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(47,3-55,29)
                                                                        (=
                                                                         @x17
                                                                         (Prims.op_Addition
                                                                          @x15
                                                                          (BoxInt 1))))
                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(47,3-55,29)
                                                                       (forall ((@x18 Term))
                                                                        (! (implies
                                                                          (HasType
                                                                           @x18
                                                                           (FStar.Pervasives.Native.tuple2
                                                                            U_zero
                                                                            U_zero
                                                                            (FStar.Fin.in_
                                                                             U_zero
                                                                             (FStar.Fin.under
                                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                             x_5d5fd0f2e904fba78f4deddbfe99dd25_1)
                                                                            (FStar.Fin.in_
                                                                             U_zero
                                                                             (FStar.Fin.under
                                                                              x_bb4e1c9af0265270f8e7a5f250f730e2_0)
                                                                             x_5d5fd0f2e904fba78f4deddbfe99dd25_1)))
                                                                          ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(47,3-55,29)
                                                                          (Valid
                                                                           ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(47,3-55,29)
                                                                           (ApplyTT @x8 @x18)))
                                                                         :qid @query.79)))
                                                                      :qid @query.78))))
                                                                  :qid @query.77))))
                                                              :qid @query.76)))
                                                           :qid @query.75))))
                                                       :qid @query.46))))
                                                   :qid @query.45))))
                                               :qid @query.44)))
                                            :qid @query.43))))
                                        :qid @query.36))))))
                                  :qid @query.16)))
                               :qid @query.14)))
                            :qid @query.13))))
                        :qid @query.12))))
                    :qid @query.10)))
                 :qid @query.9))))
             :qid @query.8)))))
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
(echo "label_50")
(echo "label_49")
(echo "label_48")
(echo "label_47")
(echo "label_46")
(echo "label_45")
(echo "label_44")
(echo "label_43")
(echo "label_42")
(echo "label_41")
(echo "label_40")
(echo "label_39")
(echo "label_38")
(echo "label_37")
(echo "label_36")
(echo "label_35")
(echo "label_34")
(echo "label_33")
(echo "label_32")
(echo "label_31")
(echo "label_30")
(echo "label_29")
(echo "label_28")
(echo "label_27")
(echo "label_26")
(echo "label_25")
(echo "label_24")
(echo "label_23")
(echo "label_22")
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

; QUERY ID: (FStar.Fin.pigeonhole, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bf7de7b603590febf501d95feba1290c (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bf7de7b603590febf501d95feba1290c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bf7de7b603590febf501d95feba1290c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bf7de7b603590febf501d95feba1290c))
  :named refinement_kinding_Tm_refine_bf7de7b603590febf501d95feba1290c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bf7de7b603590febf501d95feba1290c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x2)))
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
      ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
      (Valid
       ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
       (Prims.precedes U_zero U_zero Prims.nat Prims.nat @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bf7de7b603590febf501d95feba1290c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bf7de7b603590febf501d95feba1290c))
  :named refinement_interpretation_Tm_refine_bf7de7b603590febf501d95feba1290c))
; haseq for Tm_refine_bf7de7b603590febf501d95feba1290c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(47,3-55,29); use=FStar.Fin.fst(47,3-55,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bf7de7b603590febf501d95feba1290c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bf7de7b603590febf501d95feba1290c @x0 @x1))))
    :qid haseqTm_refine_bf7de7b603590febf501d95feba1290c))
  :named haseqTm_refine_bf7de7b603590febf501d95feba1290c))
(declare-fun Tm_refine_1f84271f661534a00a661a9c60dfa805 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1) (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1) (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_1f84271f661534a00a661a9c60dfa805))
  :named refinement_kinding_Tm_refine_1f84271f661534a00a661a9c60dfa805))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)))
      ;; def=FStar.Fin.fsti(74,16-74,30); use=FStar.Fin.fst(46,8-46,18)
      (>
       (BoxInt_proj_0 (FStar.Seq.Base.length U_zero (FStar.Fin.under @x2) @x3))
       (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1f84271f661534a00a661a9c60dfa805))
  :named refinement_interpretation_Tm_refine_1f84271f661534a00a661a9c60dfa805))
; haseq for Tm_refine_1f84271f661534a00a661a9c60dfa805
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Fin.fst(46,8-46,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)
        (FStar.Fin.in_ U_zero (FStar.Fin.under @x0) @x1)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x0 @x1))))
    :qid haseqTm_refine_1f84271f661534a00a661a9c60dfa805))
  :named haseqTm_refine_1f84271f661534a00a661a9c60dfa805))
; Encoding query formula : forall (n: Prims.nat)
;   (s: FStar.Seq.Base.seq (FStar.Fin.under n))
;   (n: Prims.nat)
;   (s: FStar.Seq.Base.seq (FStar.Fin.under n) {n << n})
;   (_: _: (FStar.Fin.in_ s & FStar.Fin.in_ s){FStar.Seq.Base.length s > n}).
;   (* - Could not prove post-condition *)
;   forall (b: FStar.Fin.in_ s) (b: FStar.Fin.in_ s).
;     _ == (b, b) ==> b < b ==> Prims.hasEq (FStar.Fin.under n)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec pigeonhole’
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
   ;; def=FStar.Fin.fst(46,0-55,29); use=FStar.Fin.fst(46,0-55,29)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.Seq.Base.seq U_zero (FStar.Fin.under @x0)))
       (HasType @x2 Prims.nat)
       (HasType @x3 (Tm_refine_bf7de7b603590febf501d95feba1290c @x2 @x0))
       (HasType @x4 (Tm_refine_1f84271f661534a00a661a9c60dfa805 @x2 @x3)))
      ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(46,8-46,18)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Fin.fst(46,8-46,18)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3))
             ;; def=FStar.Fin.fsti(75,21-75,27); use=FStar.Fin.fst(46,8-46,18)
             (=
              @x4
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)
               (FStar.Fin.in_ U_zero (FStar.Fin.under @x2) @x3)
               @x5
               @x6))
             ;; def=FStar.Fin.fsti(75,32-75,39); use=FStar.Fin.fst(46,8-46,18)
             (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x6)))
            ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fst(46,8-46,18)
            (or
             label_1
             ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fst(46,8-46,18)
             (Valid
              ;; def=Prims.fst(90,23-90,30); use=FStar.Fin.fst(46,8-46,18)
              (Prims.hasEq U_zero (FStar.Fin.under @x2)))))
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

; QUERY ID: (FStar.Fin.pigeonhole, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.binary_relation (Universe Term) Term)
(declare-fun FStar.Fin.is_reflexive (Universe Term Term) Term)
(declare-fun FStar.Fin.is_reflexive@tok (Universe) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 (Term Universe Term) Term)
; r: binary_relation a -> prop
(declare-fun Tm_arrow_688a96d9c77660fee01792d246d77f84 (Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; interpretation_Tm_arrow_688a96d9c77660fee01792d246d77f84
;;; Fact-ids: Name FStar.Fin.is_reflexive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(97,21-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_688a96d9c77660fee01792d246d77f84 @u1))
     (and
      ;; def=FStar.Fin.fsti(97,21-97,56); use=FStar.Fin.fst(58,4-58,16)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Fin.binary_relation @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_688a96d9c77660fee01792d246d77f84.1))
      (IsTotFun @x0)
      ;; def=FStar.Fin.fsti(97,21-97,56); use=FStar.Fin.fst(58,4-58,16)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Fin_interpretation_Tm_arrow_688a96d9c77660fee01792d246d77f84.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_688a96d9c77660fee01792d246d77f84 @u1)))
    :qid FStar.Fin_interpretation_Tm_arrow_688a96d9c77660fee01792d246d77f84))
  :named FStar.Fin_interpretation_Tm_arrow_688a96d9c77660fee01792d246d77f84))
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
; Equation for FStar.Fin.binary_relation
;;; Fact-ids: Name FStar.Fin.binary_relation; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(91,5-91,20); use=FStar.Fin.fsti(91,5-91,20)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Fin.binary_relation @u0 @x1) (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0))
    :pattern ((FStar.Fin.binary_relation @u0 @x1))
    :qid equation_FStar.Fin.binary_relation))
  :named equation_FStar.Fin.binary_relation))
; function token typing
;;; Fact-ids: Name FStar.Fin.is_reflexive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(58,4-58,16); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Fin.is_reflexive@tok @u0) (Tm_arrow_688a96d9c77660fee01792d246d77f84 @u0))
    :pattern ((FStar.Fin.is_reflexive@tok @u0))
    :qid function_token_typing_FStar.Fin.is_reflexive))
  :named function_token_typing_FStar.Fin.is_reflexive))
; interpretation_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u2 @x3) @x0)
     (Prims.b2t (ApplyTT (ApplyTT @x3 @x0) @x0)))
    :pattern ((ApplyTT (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
  :named interpretation_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
; kinding_Tm_arrow_688a96d9c77660fee01792d246d77f84
;;; Fact-ids: Name FStar.Fin.is_reflexive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(97,21-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_688a96d9c77660fee01792d246d77f84 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_688a96d9c77660fee01792d246d77f84 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_688a96d9c77660fee01792d246d77f84))
  :named kinding_Tm_arrow_688a96d9c77660fee01792d246d77f84))
; kinding_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u0 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.List.Tot.Properties.fsti(434,15-434,20); use=FStar.List.Tot.Properties.fsti(434,15-434,20)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_8210668bd76a2fc50761a03cebe355d2.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x1 @u0 @x2))))
    :qid l_quant_interp_8210668bd76a2fc50761a03cebe355d2))
  :named l_quant_interp_8210668bd76a2fc50761a03cebe355d2))
; Name-token correspondence
;;; Fact-ids: Name FStar.Fin.is_reflexive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(58,4-58,16); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Fin.fst(58,4-58,16); use=FStar.Fin.fst(58,4-58,16)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Fin.is_reflexive@tok @u0) @x1) @x2)
       (FStar.Fin.is_reflexive @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Fin.is_reflexive@tok @u0) @x1) @x2))
      :pattern ((FStar.Fin.is_reflexive @u0 @x1 @x2))
      :qid token_correspondence_FStar.Fin.is_reflexive.1))
    :pattern ((FStar.Fin.is_reflexive@tok @u0))
    :qid token_correspondence_FStar.Fin.is_reflexive))
  :named token_correspondence_FStar.Fin.is_reflexive))
; free var typing
;;; Fact-ids: Name FStar.Fin.binary_relation; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(91,5-91,20); use=FStar.Fin.fsti(91,5-91,20)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Fin.binary_relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Fin.binary_relation @u0 @x1))
    :qid typing_FStar.Fin.binary_relation))
  :named typing_FStar.Fin.binary_relation))
; free var typing
;;; Fact-ids: Name FStar.Fin.is_reflexive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(58,4-58,16); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Fin.binary_relation @u0 @x1)))
     (HasType (FStar.Fin.is_reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Fin.is_reflexive @u0 @x1 @x2))
    :qid typing_FStar.Fin.is_reflexive))
  :named typing_FStar.Fin.is_reflexive))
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
; typing_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(434,4-434,21); use=FStar.List.Tot.Properties.fsti(434,4-434,21)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x0 @u1 @x2))
    :qid typing_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
  :named typing_Tm_abs_be21c87a7a229905e7e86bc15dfe01c5))
(push) ;; push{1
; universe local constant
(declare-fun uu___48 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; r: binary_relation a -> prop
(declare-fun Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 (Universe Term) Term)
; kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2))
     (and
      ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Fin.binary_relation @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
(declare-fun Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c (Universe Term) Term)
; typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1)
     (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1))
    :pattern ((Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1))
    :qid typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0))
    :qid interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Fin.is_reflexive @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Fin.is_reflexive@tok @u0) @x1) @x2))
    :pattern ((FStar.Fin.is_reflexive @u0 @x1 @x2))
    :qid @kick_partial_app_5bad156e8b72ede18291922187224e4e))
  :named @kick_partial_app_5bad156e8b72ede18291922187224e4e))
; Encoding query formula : forall (a: Type) (r: FStar.Fin.binary_relation a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: a). r x x) /\
;     (forall (pure_result: Prims.unit). FStar.Fin.is_reflexive r ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun r -> forall (x: a). r x x) == FStar.Fin.is_reflexive ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_reflexive_intro’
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
      (and (HasType @x0 (Tm_type uu___48)) (HasType @x1 (FStar.Fin.binary_relation uu___48 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Fin.fsti(102,20-102,39); use=FStar.Fin.fst(66,30-66,78)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 @x0)
             ;; def=FStar.Fin.fsti(102,34-102,39); use=FStar.Fin.fst(66,30-66,78)
             (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x3)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(66,30-66,78)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Fin.fsti(102,50-102,64); use=FStar.Fin.fst(66,30-66,78)
              (or
               label_2
               ;; def=FStar.Fin.fsti(102,50-102,64); use=FStar.Fin.fst(66,30-66,78)
               (Valid
                ;; def=FStar.Fin.fsti(102,50-102,64); use=FStar.Fin.fst(66,30-66,78)
                (FStar.Fin.is_reflexive uu___48 @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(66,30-66,78)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(66,30-66,78)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(66,30-66,78)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(66,30-66,78)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(66,30-66,78)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(66,30-66,43)
             (=
              (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c uu___48 @x0)
              (ApplyTT (FStar.Fin.is_reflexive@tok uu___48) @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(66,30-66,78)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(66,30-66,78)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Fin.is_reflexive_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___48 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; r: binary_relation a -> prop
(declare-fun Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 (Universe Term) Term)
; kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2))
     (and
      ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Fin.binary_relation @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
(declare-fun Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c (Universe Term) Term)
; typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1)
     (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1))
    :pattern ((Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1))
    :qid typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0))
    :qid interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Fin.is_reflexive @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Fin.is_reflexive@tok @u0) @x1) @x2))
    :pattern ((FStar.Fin.is_reflexive @u0 @x1 @x2))
    :qid @kick_partial_app_5bad156e8b72ede18291922187224e4e))
  :named @kick_partial_app_5bad156e8b72ede18291922187224e4e))
; Encoding query formula : forall (a: Type) (r: FStar.Fin.binary_relation a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: a). r x x) /\
;     (forall (pure_result: Prims.unit). FStar.Fin.is_reflexive r ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun r -> forall (x: a). r x x) == FStar.Fin.is_reflexive ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_symmetric_intro’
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
      (and (HasType @x0 (Tm_type uu___48)) (HasType @x1 (FStar.Fin.binary_relation uu___48 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Fin.fsti(105,20-105,39); use=FStar.Fin.fst(68,30-68,78)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 @x0)
             ;; def=FStar.Fin.fsti(105,34-105,39); use=FStar.Fin.fst(68,30-68,78)
             (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x3)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(68,30-68,78)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Fin.fsti(105,50-105,64); use=FStar.Fin.fst(68,30-68,78)
              (or
               label_2
               ;; def=FStar.Fin.fsti(105,50-105,64); use=FStar.Fin.fst(68,30-68,78)
               (Valid
                ;; def=FStar.Fin.fsti(105,50-105,64); use=FStar.Fin.fst(68,30-68,78)
                (FStar.Fin.is_reflexive uu___48 @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(68,30-68,78)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(68,30-68,78)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(68,30-68,78)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(68,30-68,78)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(68,30-68,78)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(68,30-68,43)
             (=
              (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c uu___48 @x0)
              (ApplyTT (FStar.Fin.is_reflexive@tok uu___48) @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(68,30-68,78)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(68,30-68,78)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Fin.is_symmetric_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___48 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; r: binary_relation a -> prop
(declare-fun Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 (Universe Term) Term)
; kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2))
     (and
      ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Fin.binary_relation @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
(declare-fun Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c (Universe Term) Term)
; typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1)
     (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1))
    :pattern ((Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1))
    :qid typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0))
    :qid interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Fin.is_reflexive @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Fin.is_reflexive@tok @u0) @x1) @x2))
    :pattern ((FStar.Fin.is_reflexive @u0 @x1 @x2))
    :qid @kick_partial_app_5bad156e8b72ede18291922187224e4e))
  :named @kick_partial_app_5bad156e8b72ede18291922187224e4e))
; Encoding query formula : forall (a: Type) (r: FStar.Fin.binary_relation a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (x: a). r x x) /\
;     (forall (pure_result: Prims.unit). FStar.Fin.is_reflexive r ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun r -> forall (x: a). r x x) == FStar.Fin.is_reflexive ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_transitive_intro’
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
      (and (HasType @x0 (Tm_type uu___48)) (HasType @x1 (FStar.Fin.binary_relation uu___48 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Fin.fsti(108,20-108,39); use=FStar.Fin.fst(70,31-70,79)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 @x0)
             ;; def=FStar.Fin.fsti(108,34-108,39); use=FStar.Fin.fst(70,31-70,79)
             (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x3)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(70,31-70,79)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Fin.fsti(108,50-108,64); use=FStar.Fin.fst(70,31-70,79)
              (or
               label_2
               ;; def=FStar.Fin.fsti(108,50-108,64); use=FStar.Fin.fst(70,31-70,79)
               (Valid
                ;; def=FStar.Fin.fsti(108,50-108,64); use=FStar.Fin.fst(70,31-70,79)
                (FStar.Fin.is_reflexive uu___48 @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(70,31-70,79)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(70,31-70,79)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(70,31-70,79)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(70,31-70,79)
               (ApplyTT @x2 @x3)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(70,31-70,79)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(70,31-70,44)
             (=
              (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c uu___48 @x0)
              (ApplyTT (FStar.Fin.is_reflexive@tok uu___48) @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(70,31-70,79)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(70,31-70,79)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Fin.is_transitive_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.equivalence_relation (Universe Term) Term)
(declare-fun FStar.Fin.is_symmetric (Universe Term Term) Term)
(declare-fun FStar.Fin.is_transitive (Universe Term Term) Term)
(declare-fun Tm_refine_9400e8f17f292acb0331e5d3802a027b (Universe Term) Term)
; Equation for FStar.Fin.equivalence_relation
;;; Fact-ids: Name FStar.Fin.equivalence_relation; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(111,5-111,25); use=FStar.Fin.fsti(111,5-111,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Fin.equivalence_relation @u0 @x1)
     (Tm_refine_9400e8f17f292acb0331e5d3802a027b @u0 @x1))
    :pattern ((FStar.Fin.equivalence_relation @u0 @x1))
    :qid equation_FStar.Fin.equivalence_relation))
  :named equation_FStar.Fin.equivalence_relation))
; haseq for Tm_refine_9400e8f17f292acb0331e5d3802a027b
;;; Fact-ids: Name FStar.Fin.equivalence_relation; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(112,4-112,79); use=FStar.Fin.fsti(112,4-112,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_9400e8f17f292acb0331e5d3802a027b @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Fin.binary_relation @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_9400e8f17f292acb0331e5d3802a027b @u0 @x1))))
    :qid haseqTm_refine_9400e8f17f292acb0331e5d3802a027b))
  :named haseqTm_refine_9400e8f17f292acb0331e5d3802a027b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Fin.equivalence_relation; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(112,4-112,79); use=FStar.Fin.fsti(112,4-112,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9400e8f17f292acb0331e5d3802a027b @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Fin.binary_relation @u2 @x3))
      ;; def=FStar.Fin.fsti(112,26-112,40); use=FStar.Fin.fsti(112,26-112,40)
      (Valid
       ;; def=FStar.Fin.fsti(112,26-112,40); use=FStar.Fin.fsti(112,26-112,40)
       (FStar.Fin.is_reflexive @u2 @x3 @x1))
      ;; def=FStar.Fin.fsti(112,44-112,58); use=FStar.Fin.fsti(112,44-112,58)
      (Valid
       ;; def=FStar.Fin.fsti(112,44-112,58); use=FStar.Fin.fsti(112,44-112,58)
       (FStar.Fin.is_symmetric @u2 @x3 @x1))
      ;; def=FStar.Fin.fsti(112,62-112,77); use=FStar.Fin.fsti(112,62-112,77)
      (Valid
       ;; def=FStar.Fin.fsti(112,62-112,77); use=FStar.Fin.fsti(112,62-112,77)
       (FStar.Fin.is_transitive @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9400e8f17f292acb0331e5d3802a027b @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_9400e8f17f292acb0331e5d3802a027b))
  :named refinement_interpretation_Tm_refine_9400e8f17f292acb0331e5d3802a027b))
; refinement kinding
;;; Fact-ids: Name FStar.Fin.equivalence_relation; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(112,4-112,79); use=FStar.Fin.fsti(112,4-112,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_9400e8f17f292acb0331e5d3802a027b @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_9400e8f17f292acb0331e5d3802a027b @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_9400e8f17f292acb0331e5d3802a027b))
  :named refinement_kinding_Tm_refine_9400e8f17f292acb0331e5d3802a027b))
; free var typing
;;; Fact-ids: Name FStar.Fin.equivalence_relation; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(111,5-111,25); use=FStar.Fin.fsti(111,5-111,25)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Fin.equivalence_relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Fin.equivalence_relation @u0 @x1))
    :qid typing_FStar.Fin.equivalence_relation))
  :named typing_FStar.Fin.equivalence_relation))
; free var typing
;;; Fact-ids: Name FStar.Fin.is_symmetric; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(61,4-61,16); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Fin.binary_relation @u0 @x1)))
     (HasType (FStar.Fin.is_symmetric @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Fin.is_symmetric @u0 @x1 @x2))
    :qid typing_FStar.Fin.is_symmetric))
  :named typing_FStar.Fin.is_symmetric))
; free var typing
;;; Fact-ids: Name FStar.Fin.is_transitive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(64,4-64,17); use=FStar.Fin.fst(64,4-64,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Fin.binary_relation @u0 @x1)))
     (HasType (FStar.Fin.is_transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Fin.is_transitive @u0 @x1 @x2))
    :qid typing_FStar.Fin.is_transitive))
  :named typing_FStar.Fin.is_transitive))
(push) ;; push{1
; universe local constant
(declare-fun uu___32 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; r: binary_relation a -> prop
(declare-fun Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 (Universe Term) Term)
; kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2))
     (and
      ;; def=FStar.Fin.fsti(97,31-97,56); use=FStar.Fin.fst(58,4-58,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Fin.binary_relation @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
(declare-fun Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c (Universe Term) Term)
; typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1)
     (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1))
    :pattern ((Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u0 @x1))
    :qid typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named typing_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(58,25-58,50); use=FStar.Fin.fst(58,25-58,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_be21c87a7a229905e7e86bc15dfe01c5 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c @u1 @x2) @x0))
    :qid interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
  :named interpretation_Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Fin.is_reflexive @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Fin.is_reflexive@tok @u0) @x1) @x2))
    :pattern ((FStar.Fin.is_reflexive @u0 @x1 @x2))
    :qid @kick_partial_app_836cba82f2a281364f9d28bbffa87e3c))
  :named @kick_partial_app_836cba82f2a281364f9d28bbffa87e3c))
; Encoding query formula : forall (a: Type) (_: FStar.Fin.equivalence_relation a) (_: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). _ _ _ ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun r -> forall (x: a). r x x) == FStar.Fin.is_reflexive ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let refl_lemma’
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
       (HasType @x0 (Tm_type uu___32))
       (HasType @x1 (FStar.Fin.equivalence_relation uu___32 @x0))
       (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(72,29-72,77)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Fin.fsti(115,10-115,18); use=FStar.Fin.fst(72,29-72,77)
              (or
               label_2
               ;; def=FStar.Fin.fsti(115,10-115,18); use=FStar.Fin.fst(72,29-72,77)
               (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(72,29-72,77)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(72,29-72,77)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(72,29-72,77)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(72,29-72,77)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(72,29-72,77)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(72,29-72,42)
             (=
              (Tm_abs_d0eb0d3e6f2aad741a8c46c9ba66fe0c uu___32 @x0)
              (ApplyTT (FStar.Fin.is_reflexive@tok uu___32) @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(72,29-72,77)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(72,29-72,77)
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

; QUERY ID: (FStar.Fin.refl_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.is_symmetric@tok (Universe) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; function token typing
;;; Fact-ids: Name FStar.Fin.is_symmetric; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(61,4-61,16); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Fin.is_symmetric@tok @u0) (Tm_arrow_688a96d9c77660fee01792d246d77f84 @u0))
    :pattern ((FStar.Fin.is_symmetric@tok @u0))
    :qid function_token_typing_FStar.Fin.is_symmetric))
  :named function_token_typing_FStar.Fin.is_symmetric))
; Name-token correspondence
;;; Fact-ids: Name FStar.Fin.is_symmetric; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(61,4-61,16); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Fin.fst(61,4-61,16); use=FStar.Fin.fst(61,4-61,16)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Fin.is_symmetric@tok @u0) @x1) @x2)
       (FStar.Fin.is_symmetric @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Fin.is_symmetric@tok @u0) @x1) @x2))
      :pattern ((FStar.Fin.is_symmetric @u0 @x1 @x2))
      :qid token_correspondence_FStar.Fin.is_symmetric.1))
    :pattern ((FStar.Fin.is_symmetric@tok @u0))
    :qid token_correspondence_FStar.Fin.is_symmetric))
  :named token_correspondence_FStar.Fin.is_symmetric))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___47 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 (Term Universe Term Term) Term)
; typing_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))
  :named typing_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))
; interpretation_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 U_zero Prims.bool (ApplyTT (ApplyTT @x3 @x4) @x0) (ApplyTT (ApplyTT @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))
  :named interpretation_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))

(declare-fun Tm_abs_422ed4c66fe28ba61b3596200f2dde52 (Term Universe Term) Term)
; typing_Tm_abs_422ed4c66fe28ba61b3596200f2dde52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x0 @u1 @x2))
    :qid typing_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
  :named typing_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
; interpretation_Tm_abs_422ed4c66fe28ba61b3596200f2dde52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
  :named interpretation_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u0 @x2)))
     ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.Fin.fst(61,43-61,61); use=FStar.Fin.fst(61,43-61,61)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_536f6dc0862c8fec5626373b6ee6868d.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u0 @x2))))
    :qid l_quant_interp_536f6dc0862c8fec5626373b6ee6868d))
  :named l_quant_interp_536f6dc0862c8fec5626373b6ee6868d))
; r: binary_relation a -> prop
(declare-fun Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 (Universe Term) Term)
; kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2))
     (and
      ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Fin.binary_relation @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
(declare-fun Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 (Universe Term) Term)
; typing_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u0 @x1)
     (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1))
    :pattern ((Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u0 @x1))
    :qid typing_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
  :named typing_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
; interpretation_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
  :named interpretation_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Fin.is_symmetric @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Fin.is_symmetric@tok @u0) @x1) @x2))
    :pattern ((FStar.Fin.is_symmetric @u0 @x1 @x2))
    :qid @kick_partial_app_7adccbbc0fee8dd282818352226ab53b))
  :named @kick_partial_app_7adccbbc0fee8dd282818352226ab53b))
; Encoding query formula : forall (a: Type) (_: FStar.Fin.equivalence_relation a) (_: a) (_: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). _ _ _ == _ _ _ ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun r -> forall (x: a) (y: a). r x y == r y x) == FStar.Fin.is_symmetric ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let symm_lemma’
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
       (HasType @x0 (Tm_type uu___47))
       (HasType @x1 (FStar.Fin.equivalence_relation uu___47 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(74,29-74,77)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Fin.fsti(118,10-118,28); use=FStar.Fin.fst(74,29-74,77)
              (or
               label_2
               ;; def=FStar.Fin.fsti(118,10-118,28); use=FStar.Fin.fst(74,29-74,77)
               (= (ApplyTT (ApplyTT @x1 @x2) @x3) (ApplyTT (ApplyTT @x1 @x3) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(74,29-74,77)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(74,29-74,77)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(74,29-74,77)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(74,29-74,77)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(74,29-74,77)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(74,29-74,42)
             (=
              (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 uu___47 @x0)
              (ApplyTT (FStar.Fin.is_symmetric@tok uu___47) @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(74,29-74,77)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(74,29-74,77)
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

; QUERY ID: (FStar.Fin.symm_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.is_transitive@tok (Universe) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_50d7720ebdf33252e1fb372e7c12759a (Term Universe Term Term) Term)
(declare-fun Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 (Term Universe Term) Term)
(declare-fun Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d (Term Universe Term Term Term) Term)
; function token typing
;;; Fact-ids: Name FStar.Fin.is_transitive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(64,4-64,17); use=FStar.Fin.fst(64,4-64,17)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Fin.is_transitive@tok @u0) (Tm_arrow_688a96d9c77660fee01792d246d77f84 @u0))
    :pattern ((FStar.Fin.is_transitive@tok @u0))
    :qid function_token_typing_FStar.Fin.is_transitive))
  :named function_token_typing_FStar.Fin.is_transitive))
; interpretation_Tm_abs_50d7720ebdf33252e1fb372e7c12759a
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
  :named interpretation_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
; interpretation_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,18-436,55); use=FStar.List.Tot.Properties.fsti(436,18-436,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
  :named interpretation_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
; interpretation_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and
       (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x5))
       (Prims.b2t (ApplyTT (ApplyTT @x3 @x5) @x0)))
      (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x0))))
    :pattern ((ApplyTT (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
  :named interpretation_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,7-436,56); use=FStar.List.Tot.Properties.fsti(436,7-436,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u0 @x2)))
     ;; def=FStar.List.Tot.Properties.fsti(436,7-436,56); use=FStar.List.Tot.Properties.fsti(436,7-436,56)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.List.Tot.Properties.fsti(436,25-436,32); use=FStar.List.Tot.Properties.fsti(436,25-436,32)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.List.Tot.Properties.fsti(436,36-436,43); use=FStar.List.Tot.Properties.fsti(436,36-436,43)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.List.Tot.Properties.fsti(436,48-436,55); use=FStar.List.Tot.Properties.fsti(436,48-436,55)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_cd3bbbc16445a7278b2cc1c85bb60881.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x1 @u0 @x2))))
    :qid l_quant_interp_cd3bbbc16445a7278b2cc1c85bb60881))
  :named l_quant_interp_cd3bbbc16445a7278b2cc1c85bb60881))
; Name-token correspondence
;;; Fact-ids: Name FStar.Fin.is_transitive; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fst(64,4-64,17); use=FStar.Fin.fst(64,4-64,17)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Fin.fst(64,4-64,17); use=FStar.Fin.fst(64,4-64,17)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Fin.is_transitive@tok @u0) @x1) @x2)
       (FStar.Fin.is_transitive @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Fin.is_transitive@tok @u0) @x1) @x2))
      :pattern ((FStar.Fin.is_transitive @u0 @x1 @x2))
      :qid token_correspondence_FStar.Fin.is_transitive.1))
    :pattern ((FStar.Fin.is_transitive@tok @u0))
    :qid token_correspondence_FStar.Fin.is_transitive))
  :named token_correspondence_FStar.Fin.is_transitive))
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
; typing_Tm_abs_50d7720ebdf33252e1fb372e7c12759a
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_50d7720ebdf33252e1fb372e7c12759a @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
  :named typing_Tm_abs_50d7720ebdf33252e1fb372e7c12759a))
; typing_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,18-436,55); use=FStar.List.Tot.Properties.fsti(436,18-436,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x0 @u1 @x2))
    :qid typing_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
  :named typing_Tm_abs_87494efd7dfc6cf9fb47f8d245068b03))
; typing_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d
;;; Fact-ids: Name FStar.List.Tot.Properties.total_order; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(436,21-436,55); use=FStar.List.Tot.Properties.fsti(436,21-436,55)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
  :named typing_Tm_abs_bc7947a7e7821be4a4aa4064cdfb8f4d))
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 (Term Universe Term Term) Term)
; typing_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))
  :named typing_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))
; interpretation_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 U_zero Prims.bool (ApplyTT (ApplyTT @x3 @x4) @x0) (ApplyTT (ApplyTT @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))
  :named interpretation_Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897))

(declare-fun Tm_abs_422ed4c66fe28ba61b3596200f2dde52 (Term Universe Term) Term)
; typing_Tm_abs_422ed4c66fe28ba61b3596200f2dde52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x0 @u1 @x2))
    :qid typing_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
  :named typing_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
; interpretation_Tm_abs_422ed4c66fe28ba61b3596200f2dde52
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,32-61,61); use=FStar.Fin.fst(61,32-61,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dd8b7e8c98fee6a74674c5cbb039c897 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
  :named interpretation_Tm_abs_422ed4c66fe28ba61b3596200f2dde52))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u0 @x2)))
     ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.Fin.fst(61,43-61,61); use=FStar.Fin.fst(61,43-61,61)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_536f6dc0862c8fec5626373b6ee6868d.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x1 @u0 @x2))))
    :qid l_quant_interp_536f6dc0862c8fec5626373b6ee6868d))
  :named l_quant_interp_536f6dc0862c8fec5626373b6ee6868d))
; r: binary_relation a -> prop
(declare-fun Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 (Universe Term) Term)
; kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named kinding_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_pre_typing_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
; interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2))
     (and
      ;; def=FStar.Fin.fsti(98,31-98,56); use=FStar.Fin.fst(61,4-61,16)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Fin.binary_relation @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
  :named FStar.Fin_interpretation_Tm_arrow_e5816dfa2d6442243cd1df76dfac7099))
(declare-fun Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 (Universe Term) Term)
; typing_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u0 @x1)
     (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1))
    :pattern ((Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u0 @x1))
    :qid typing_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
  :named typing_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
; interpretation_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(61,25-61,61); use=FStar.Fin.fst(61,25-61,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_422ed4c66fe28ba61b3596200f2dde52 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
  :named interpretation_Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Fin.is_symmetric @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Fin.is_symmetric@tok @u0) @x1) @x2))
    :pattern ((FStar.Fin.is_symmetric @u0 @x1 @x2))
    :qid @kick_partial_app_1ab79df17091c728c5941b30438651cc))
  :named @kick_partial_app_1ab79df17091c728c5941b30438651cc))








(declare-fun Tm_abs_d3bb194568046cc6effc4206d859ecd3 (Universe Term) Term)
; typing_Tm_abs_d3bb194568046cc6effc4206d859ecd3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(64,25-64,73); use=FStar.Fin.fst(64,25-64,73)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_d3bb194568046cc6effc4206d859ecd3 @u0 @x1)
     (Tm_arrow_e5816dfa2d6442243cd1df76dfac7099 @u0 @x1))
    :pattern ((Tm_abs_d3bb194568046cc6effc4206d859ecd3 @u0 @x1))
    :qid typing_Tm_abs_d3bb194568046cc6effc4206d859ecd3))
  :named typing_Tm_abs_d3bb194568046cc6effc4206d859ecd3))
; interpretation_Tm_abs_d3bb194568046cc6effc4206d859ecd3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(64,25-64,73); use=FStar.Fin.fst(64,25-64,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d3bb194568046cc6effc4206d859ecd3 @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_87494efd7dfc6cf9fb47f8d245068b03 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d3bb194568046cc6effc4206d859ecd3 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_d3bb194568046cc6effc4206d859ecd3))
  :named interpretation_Tm_abs_d3bb194568046cc6effc4206d859ecd3))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Fin.is_transitive @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Fin.is_transitive@tok @u0) @x1) @x2))
    :pattern ((FStar.Fin.is_transitive @u0 @x1 @x2))
    :qid @kick_partial_app_5d6340c72d6ba61198a03aac51a1c17c))
  :named @kick_partial_app_5d6340c72d6ba61198a03aac51a1c17c))
; Encoding query formula : forall (a: Type) (_: FStar.Fin.equivalence_relation a) (_: a) (_: a) (_: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (_ _ _ \/ _ _ _) /\ (_ _ _ \/ _ _ _) /\
;     (forall (pure_result: Prims.unit). _ _ _ && _ _ _ ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun r -> forall (x: a) (y: a) (z: a). r x y /\ r y z ==> r x z) == FStar.Fin.is_transitive ==>
;         (forall (pure_result: Prims.unit).
;             (fun r -> forall (x: a) (y: a). r x y == r y x) == FStar.Fin.is_symmetric ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let trans_lemma’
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
       (HasType @x0 (Tm_type uu___72))
       (HasType @x1 (FStar.Fin.equivalence_relation uu___72 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Fin.fsti(121,20-121,38); use=FStar.Fin.fst(76,29-77,77)
          (or
           ;; def=FStar.Fin.fsti(121,21-121,27); use=FStar.Fin.fst(76,29-77,77)
           (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x3))
           ;; def=FStar.Fin.fsti(121,31-121,37); use=FStar.Fin.fst(76,29-77,77)
           (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x2)))
          ;; def=FStar.Fin.fsti(121,42-121,60); use=FStar.Fin.fst(76,29-77,77)
          (or
           ;; def=FStar.Fin.fsti(121,43-121,49); use=FStar.Fin.fst(76,29-77,77)
           (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) @x4))
           ;; def=FStar.Fin.fsti(121,53-121,59); use=FStar.Fin.fst(76,29-77,77)
           (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x4) @x3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(76,29-77,77)
          (forall ((@x6 Term))
           (! (implies
             (and
              (or label_1 (HasType @x6 Prims.unit))
              (or label_2 (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x2) @x4)))
              (or label_3 (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x4) @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(76,29-77,77)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(76,29-77,77)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(76,29-77,77)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(76,29-77,77)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(76,29-76,42)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(76,29-76,42)
             (=
              (Tm_abs_d3bb194568046cc6effc4206d859ecd3 uu___72 @x0)
              (ApplyTT (FStar.Fin.is_transitive@tok uu___72) @x0)))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(77,29-77,42)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.unit)
                ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(77,29-77,42)
                (=
                 (Tm_abs_a7180cf97e8d1204e5cdddb86d1fd9f2 uu___72 @x0)
                 (ApplyTT (FStar.Fin.is_symmetric@tok uu___72) @x0)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(77,29-77,42)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(77,29-77,42)
                (ApplyTT @x5 @x7)))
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

; QUERY ID: (FStar.Fin.trans_lemma, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Fin.contains_eq (Universe Term Term Term Term) Term)
(declare-fun FStar.Fin.contains_eq@tok (Universe) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
; eq: equivalence_relation a -> s: S.seq a -> x: a -> prop
(declare-fun Tm_arrow_5a171225ef81de1963a7f870df376354 (Universe) Term)
; interpretation_Tm_arrow_5a171225ef81de1963a7f870df376354
;;; Fact-ids: Name FStar.Fin.contains_eq; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(111,30-127,59); use=FStar.Fin.fsti(127,17-128,33)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5a171225ef81de1963a7f870df376354 @u1))
     (and
      ;; def=FStar.Fin.fsti(111,30-127,59); use=FStar.Fin.fsti(127,17-128,33)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Fin.equivalence_relation @u1 @x2))
          (HasType @x4 (FStar.Seq.Base.seq @u1 @x2))
          (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Fin_interpretation_Tm_arrow_5a171225ef81de1963a7f870df376354.1))
      (IsTotFun @x0)
      ;; def=FStar.Fin.fsti(111,30-127,59); use=FStar.Fin.fsti(127,17-128,33)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Fin_interpretation_Tm_arrow_5a171225ef81de1963a7f870df376354.2))
      ;; def=FStar.Fin.fsti(111,30-127,59); use=FStar.Fin.fsti(127,17-128,33)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Fin.equivalence_relation @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_5a171225ef81de1963a7f870df376354.3))
      ;; def=FStar.Fin.fsti(111,30-127,59); use=FStar.Fin.fsti(127,17-128,33)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Fin.equivalence_relation @u1 @x2))
          (HasType @x4 (FStar.Seq.Base.seq @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Fin_interpretation_Tm_arrow_5a171225ef81de1963a7f870df376354.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5a171225ef81de1963a7f870df376354 @u1)))
    :qid FStar.Fin_interpretation_Tm_arrow_5a171225ef81de1963a7f870df376354))
  :named FStar.Fin_interpretation_Tm_arrow_5a171225ef81de1963a7f870df376354))
; function token typing
;;; Fact-ids: Name FStar.Fin.contains_eq; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(127,4-127,15); use=FStar.Fin.fsti(127,4-127,15)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Fin.contains_eq@tok @u0) (Tm_arrow_5a171225ef81de1963a7f870df376354 @u0))
    :pattern ((FStar.Fin.contains_eq@tok @u0))
    :qid function_token_typing_FStar.Fin.contains_eq))
  :named function_token_typing_FStar.Fin.contains_eq))
; kinding_Tm_arrow_5a171225ef81de1963a7f870df376354
;;; Fact-ids: Name FStar.Fin.contains_eq; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(111,30-127,59); use=FStar.Fin.fsti(127,17-128,33)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_5a171225ef81de1963a7f870df376354 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_5a171225ef81de1963a7f870df376354 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_5a171225ef81de1963a7f870df376354))
  :named kinding_Tm_arrow_5a171225ef81de1963a7f870df376354))
; Name-token correspondence
;;; Fact-ids: Name FStar.Fin.contains_eq; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(127,4-127,15); use=FStar.Fin.fsti(127,4-127,15)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Fin.fsti(127,4-127,15); use=FStar.Fin.fsti(127,4-127,15)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Fin.contains_eq@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Fin.contains_eq@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Fin.contains_eq.1))
    :pattern ((FStar.Fin.contains_eq@tok @u0))
    :qid token_correspondence_FStar.Fin.contains_eq))
  :named token_correspondence_FStar.Fin.contains_eq))
; free var typing
;;; Fact-ids: Name FStar.Fin.contains_eq; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(127,4-127,15); use=FStar.Fin.fsti(127,4-127,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Fin.equivalence_relation @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 @x1))
     (HasType (FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Fin.contains_eq))
  :named typing_FStar.Fin.contains_eq))
; free var typing
;;; Fact-ids: Name Prims.l_Exists; Namespace Prims
(assert
 (! ;; def=Prims.fst(477,11-477,19); use=Prims.fst(477,11-477,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Exists @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Exists @u0 @x1 @x2))
    :qid typing_Prims.l_Exists))
  :named typing_Prims.l_Exists))
(push) ;; push{1
; universe local constant
(declare-fun uu___72 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; i: under (S.length s) -> Prims.GTot prop
(declare-fun Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda (Universe Term Term) Term)
; kinding_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
  :named kinding_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u2 @x3 @x4)))
    :qid FStar.Fin_pre_typing_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
  :named FStar.Fin_pre_typing_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
; interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u1 @x2 @x3))
     (and
      ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Fin.under (FStar.Seq.Base.length @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Fin_interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u1 @x2 @x3)))
    :qid FStar.Fin_interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
  :named FStar.Fin_interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
(declare-fun Tm_abs_fa7fb43e802d1c2b696f677f21218770 (Universe Term Term Term Term) Term)
; typing_Tm_abs_fa7fb43e802d1c2b696f677f21218770
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u0 @x1 @x2))
    :pattern ((Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
  :named typing_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
; interpretation_Tm_abs_fa7fb43e802d1c2b696f677f21218770
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.b2t (ApplyTT (ApplyTT @x4 @x5) (FStar.Seq.Base.index @u1 @x2 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
  :named interpretation_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2))
       (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2)))
        ;; def=FStar.Fin.fsti(128,35-128,53); use=FStar.Fin.fsti(128,35-128,53)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x3 @x4) (FStar.Seq.Base.index @u0 @x1 @x2 @x5))))
       :qid l_quant_interp_480caac7ea6ac7c44025ea4934d1a310.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2))
        (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_480caac7ea6ac7c44025ea4934d1a310))
  :named l_quant_interp_480caac7ea6ac7c44025ea4934d1a310))
; s: S.seq a -> x: a -> prop
(declare-fun Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 (Universe Term) Term)
; kinding_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(80,32-80,33); use=FStar.Fin.fst(80,59-80,60)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
  :named kinding_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(80,32-80,33); use=FStar.Fin.fst(80,59-80,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
  :named FStar.Fin_pre_typing_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
; interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(80,32-80,33); use=FStar.Fin.fst(80,59-80,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u1 @x2))
     (and
      ;; def=FStar.Fin.fst(80,32-80,33); use=FStar.Fin.fst(80,59-80,60)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (HasType @x4 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7.1))
      (IsTotFun @x0)
      ;; def=FStar.Fin.fst(80,32-80,33); use=FStar.Fin.fst(80,59-80,60)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
  :named FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
(declare-fun Tm_abs_2671dd9dc62598abfea2ecf296ac7227 (Universe Term Term) Term)
; typing_Tm_abs_2671dd9dc62598abfea2ecf296ac7227
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u0 @x1 @x2)
     (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u0 @x1))
    :pattern ((Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u0 @x1 @x2))
    :qid typing_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
  :named typing_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
; interpretation_Tm_abs_2671dd9dc62598abfea2ecf296ac7227
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u2 @x3 @x4) @x0) @x1)
     (Prims.l_Exists
      U_zero
      (FStar.Fin.under (FStar.Seq.Base.length @u2 @x3 @x0))
      (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u2 @x3 @x0 @x4 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
  :named interpretation_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Fin.contains_eq@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_f86d39e583f4d6fd6e40cdb95440f0a1))
  :named @kick_partial_app_f86d39e583f4d6fd6e40cdb95440f0a1))
; Encoding query formula : forall (a: Type) (eq: FStar.Fin.equivalence_relation a) (s: FStar.Seq.Base.seq a) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Fin.contains_eq eq s x /\
;     (forall (pure_result: Prims.unit). FStar.Seq.Base.length s > 0 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun s x ->
;             exists (i: FStar.Fin.under (FStar.Seq.Base.length s)). eq x (FStar.Seq.Base.index s i)) ==
;         FStar.Fin.contains_eq eq ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let contains_eq_means_nonempty’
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
       (HasType @x0 (Tm_type uu___72))
       (HasType @x1 (FStar.Fin.equivalence_relation uu___72 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___72 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Fin.fst(81,20-81,38); use=FStar.Fin.fst(84,4-84,50)
          (Valid
           ;; def=FStar.Fin.fst(81,20-81,38); use=FStar.Fin.fst(84,4-84,50)
           (FStar.Fin.contains_eq uu___72 @x0 @x1 @x2 @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(84,4-84,50)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Fin.fst(82,19-82,33); use=FStar.Fin.fst(84,4-84,50)
              (or
               label_2
               ;; def=FStar.Fin.fst(82,19-82,33); use=FStar.Fin.fst(84,4-84,50)
               (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___72 @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(84,4-84,50)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(84,4-84,50)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(84,4-84,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(84,4-84,50)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(84,4-84,50)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(84,4-84,17)
             (=
              (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 uu___72 @x0 @x1)
              (ApplyTT (ApplyTT (FStar.Fin.contains_eq@tok uu___72) @x0) @x1)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(84,4-84,50)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(84,4-84,50)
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

; QUERY ID: (FStar.Fin.contains_eq_means_nonempty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; Lemma: FStar.Fin.contains_eq_means_nonempty
;;; Fact-ids: Name FStar.Fin.contains_eq_means_nonempty; Namespace FStar.Fin
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Fin.equivalence_relation @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 @x1)
      ;; def=FStar.Fin.fsti(131,20-131,38); use=FStar.Fin.fst(80,4-80,30)
      (Valid
       ;; def=FStar.Fin.fsti(131,20-131,38); use=FStar.Fin.fst(80,4-80,30)
       (FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Fin.fsti(132,19-132,33); use=FStar.Fin.fst(80,4-80,30)
     (> (BoxInt_proj_0 (FStar.Seq.Base.length @u0 @x1 @x3)) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.Fin.contains_eq_means_nonempty))
  :named lemma_FStar.Fin.contains_eq_means_nonempty))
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
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
(declare-fun uu___332 () Universe)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_e0453c0748898eb91972da1fe9ddeba5 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(87,24-87,74); use=FStar.Fin.fst(87,24-87,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e0453c0748898eb91972da1fe9ddeba5 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e0453c0748898eb91972da1fe9ddeba5 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e0453c0748898eb91972da1fe9ddeba5))
  :named refinement_kinding_Tm_refine_e0453c0748898eb91972da1fe9ddeba5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(87,24-87,74); use=FStar.Fin.fst(87,24-87,74)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e0453c0748898eb91972da1fe9ddeba5 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.Fin.fst(87,31-87,49); use=FStar.Fin.fst(87,31-87,49)
      (Valid
       ;; def=FStar.Fin.fst(87,31-87,49); use=FStar.Fin.fst(87,31-87,49)
       (FStar.Fin.contains_eq @u2 @x3 @x4 @x5 @x1))
      ;; def=FStar.Fin.fst(87,53-87,71); use=FStar.Fin.fst(87,53-87,71)
      (not
       ;; def=FStar.Fin.fst(87,54-87,71); use=FStar.Fin.fst(87,54-87,71)
       (BoxBool_proj_0 (ApplyTT (ApplyTT @x4 @x1) (FStar.Seq.Properties.head @u2 @x3 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e0453c0748898eb91972da1fe9ddeba5 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e0453c0748898eb91972da1fe9ddeba5))
  :named refinement_interpretation_Tm_refine_e0453c0748898eb91972da1fe9ddeba5))
; haseq for Tm_refine_e0453c0748898eb91972da1fe9ddeba5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(87,24-87,74); use=FStar.Fin.fst(87,24-87,74)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e0453c0748898eb91972da1fe9ddeba5 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e0453c0748898eb91972da1fe9ddeba5 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e0453c0748898eb91972da1fe9ddeba5))
  :named haseqTm_refine_e0453c0748898eb91972da1fe9ddeba5))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(88,4-88,39); use=FStar.Fin.fst(89,3-93,51)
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

(declare-fun Tm_refine_e5b2b82e486931a6db1a74e7860d2220 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(92,12-92,62); use=FStar.Fin.fst(89,3-93,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e5b2b82e486931a6db1a74e7860d2220))
  :named refinement_kinding_Tm_refine_e5b2b82e486931a6db1a74e7860d2220))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(92,12-92,62); use=FStar.Fin.fst(89,3-93,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Fin.fst(92,12-92,62); use=FStar.Fin.fst(89,3-93,51)
      (exists ((@x7 Term))
       (! (and
         (HasType @x7 (FStar.Fin.under (FStar.Seq.Base.length @u2 @x3 @x4)))
         ;; def=FStar.Fin.fst(92,44-92,62); use=FStar.Fin.fst(89,3-93,51)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x5 @x6) (FStar.Seq.Base.index @u2 @x3 @x4 @x7))))
        :qid refinement_interpretation_Tm_refine_e5b2b82e486931a6db1a74e7860d2220.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e5b2b82e486931a6db1a74e7860d2220))
  :named refinement_interpretation_Tm_refine_e5b2b82e486931a6db1a74e7860d2220))
; haseq for Tm_refine_e5b2b82e486931a6db1a74e7860d2220
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(92,12-92,62); use=FStar.Fin.fst(89,3-93,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e5b2b82e486931a6db1a74e7860d2220))
  :named haseqTm_refine_e5b2b82e486931a6db1a74e7860d2220))
; x: under (S.length s) -> _: squash (eq x (S.index s x))   -> squash (exists (k: under (S.length any_result)). eq x (S.index any_result k))
(declare-fun Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Fin.fst(89,3-93,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26))
  :named kinding_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Fin.fst(89,3-93,51)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26))
  :named FStar.Fin_pre_typing_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26))
; interpretation_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Fin.fst(89,3-93,51)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Fin.fst(89,3-93,51)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x7 (FStar.Fin.under (FStar.Seq.Base.length @u1 @x2 @x3)))
          (HasType
           @x8
           (Prims.squash
            (Prims.b2t (ApplyTT (ApplyTT @x4 @x5) (FStar.Seq.Base.index @u1 @x2 @x3 @x7))))))
         (HasType
          (ApplyTT (ApplyTT @x0 @x7) @x8)
          (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 @u1 @x2 @x6 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x7) @x8))
        :qid FStar.Fin_interpretation_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26.1))
      (IsTotFun @x0)
      ;; def=FStar.Classical.Sugar.fsti(67,17-67,29); use=FStar.Fin.fst(89,3-93,51)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (FStar.Fin.under (FStar.Seq.Base.length @u1 @x2 @x3)))
         (IsTotFun (ApplyTT @x0 @x7)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.Fin_interpretation_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid FStar.Fin_interpretation_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26))
  :named FStar.Fin_interpretation_Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26))


; i: under (S.length s) -> Prims.GTot prop
(declare-fun Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda (Universe Term Term) Term)
; kinding_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
  :named kinding_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u2 @x3 @x4)))
    :qid FStar.Fin_pre_typing_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
  :named FStar.Fin_pre_typing_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
; interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u1 @x2 @x3))
     (and
      ;; def=FStar.Fin.fsti(128,14-128,32); use=FStar.Fin.fsti(128,11-128,33)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.Fin.under (FStar.Seq.Base.length @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Fin_interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u1 @x2 @x3)))
    :qid FStar.Fin_interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
  :named FStar.Fin_interpretation_Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda))
(declare-fun Tm_abs_fa7fb43e802d1c2b696f677f21218770 (Universe Term Term Term Term) Term)
; typing_Tm_abs_fa7fb43e802d1c2b696f677f21218770
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_c67b1eb84fe532f57b19a1a2d54eebda @u0 @x1 @x2))
    :pattern ((Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
  :named typing_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
; interpretation_Tm_abs_fa7fb43e802d1c2b696f677f21218770
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.b2t (ApplyTT (ApplyTT @x4 @x5) (FStar.Seq.Base.index @u1 @x2 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
  :named interpretation_Tm_abs_fa7fb43e802d1c2b696f677f21218770))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       U_zero
       (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2))
       (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2)))
        ;; def=FStar.Fin.fsti(128,35-128,53); use=FStar.Fin.fsti(128,35-128,53)
        (BoxBool_proj_0 (ApplyTT (ApplyTT @x3 @x4) (FStar.Seq.Base.index @u0 @x1 @x2 @x5))))
       :qid l_quant_interp_480caac7ea6ac7c44025ea4934d1a310.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        (FStar.Fin.under (FStar.Seq.Base.length @u0 @x1 @x2))
        (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_480caac7ea6ac7c44025ea4934d1a310))
  :named l_quant_interp_480caac7ea6ac7c44025ea4934d1a310))
; s: S.seq a -> x: a -> prop
(declare-fun Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 (Universe Term) Term)
; kinding_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(86,22-86,23); use=FStar.Fin.fst(86,50-86,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
  :named kinding_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(86,22-86,23); use=FStar.Fin.fst(86,50-86,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u2 @x3)))
    :qid FStar.Fin_pre_typing_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
  :named FStar.Fin_pre_typing_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
; interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fst(86,22-86,23); use=FStar.Fin.fst(86,50-86,51)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u1 @x2))
     (and
      ;; def=FStar.Fin.fst(86,22-86,23); use=FStar.Fin.fst(86,50-86,51)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (HasType @x4 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7.1))
      (IsTotFun @x0)
      ;; def=FStar.Fin.fst(86,22-86,23); use=FStar.Fin.fst(86,50-86,51)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u1 @x2)))
    :qid FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
  :named FStar.Fin_interpretation_Tm_arrow_e85a79230344b09ba4a27d26f69f60f7))
(declare-fun Tm_abs_2671dd9dc62598abfea2ecf296ac7227 (Universe Term Term) Term)
; typing_Tm_abs_2671dd9dc62598abfea2ecf296ac7227
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u0 @x1 @x2)
     (Tm_arrow_e85a79230344b09ba4a27d26f69f60f7 @u0 @x1))
    :pattern ((Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u0 @x1 @x2))
    :qid typing_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
  :named typing_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
; interpretation_Tm_abs_2671dd9dc62598abfea2ecf296ac7227
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Fin.fsti(128,4-128,53); use=FStar.Fin.fsti(128,4-128,53)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u2 @x3 @x4) @x0) @x1)
     (Prims.l_Exists
      U_zero
      (FStar.Fin.under (FStar.Seq.Base.length @u2 @x3 @x0))
      (Tm_abs_fa7fb43e802d1c2b696f677f21218770 @u2 @x3 @x0 @x4 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
  :named interpretation_Tm_abs_2671dd9dc62598abfea2ecf296ac7227))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Fin.contains_eq@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Fin.contains_eq @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_3283e09b81b65fe75b770729964c35c9))
  :named @kick_partial_app_3283e09b81b65fe75b770729964c35c9))
; Encoding query formula : forall (a: Type)
;   (eq: FStar.Fin.equivalence_relation a)
;   (s: FStar.Seq.Base.seq a)
;   (x: a{FStar.Fin.contains_eq eq s x /\ ~(eq x (FStar.Seq.Properties.head s))}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) FStar.Seq.Base.length s > 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Fin.contains_eq eq (FStar.Seq.Properties.tail s) x ==> p pure_result) ==>
;       FStar.Seq.Base.length s > 0 /\
;       (forall (any_result: FStar.Seq.Base.seq a).
;           s == any_result ==>
;           (forall (any_result: FStar.Seq.Base.seq a).
;               FStar.Seq.Properties.tail s == any_result ==>
;               (forall (pure_result: Prims.unit).
;                   (fun s x ->
;                       exists (i: FStar.Fin.under (FStar.Seq.Base.length s)).
;                         eq x (FStar.Seq.Base.index s i)) ==
;                   FStar.Fin.contains_eq eq ==>
;                   (exists (x: FStar.Fin.under (FStar.Seq.Base.length s)).
;                       eq x (FStar.Seq.Base.index s x)) /\
;                   (forall (any_result: Prims.unit).
;                       (forall (i: FStar.Fin.under (FStar.Seq.Base.length s))
;                           (_: Prims.squash (eq x (FStar.Seq.Base.index s i))).
;                           (* - Could not prove post-condition *)
;                           i - 1 >= 0 /\ i - 1 < FStar.Seq.Base.length any_result /\
;                           (forall (return_val: i: Prims.nat{i < FStar.Seq.Base.length any_result}).
;                               return_val == i - 1 ==>
;                               (forall (any_result: a).
;                                   FStar.Seq.Base.index any_result (i - 1) == any_result ==>
;                                   (forall (any_result: Prims.prop).
;                                       FStar.Seq.Base.index s i ==
;                                       FStar.Seq.Base.index any_result (i - 1) ==
;                                       any_result ==>
;                                       FStar.Seq.Base.index s i ==
;                                       FStar.Seq.Base.index any_result (i - 1) /\
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.Seq.Base.index s i ==
;                                           FStar.Seq.Base.index any_result (i - 1) ==>
;                                           (exists (k:
;                                               FStar.Fin.under (FStar.Seq.Base.length any_result)).
;                                               eq x (FStar.Seq.Base.index any_result k))))))) /\
;                       (forall (any_result:
;                           (
;                                 x: FStar.Fin.under (FStar.Seq.Base.length s) ->
;                                 _: Prims.squash (eq x (FStar.Seq.Base.index s x))
;                               -> Prims.squash (exists (k:
;                                       FStar.Fin.under (FStar.Seq.Base.length any_result)).
;                                       eq x (FStar.Seq.Base.index any_result k))))
;                           (any_result:
;                           Prims.squash (exists (k:
;                                 FStar.Fin.under (FStar.Seq.Base.length any_result)).
;                                 eq x (FStar.Seq.Base.index any_result k)))
;                           (any_result:
;                           Prims.squash (exists (k:
;                                 FStar.Fin.under (FStar.Seq.Base.length any_result)).
;                                 eq x (FStar.Seq.Base.index any_result k))).
;                           p any_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let tail_contains_eq’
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
       (HasType @x0 (Tm_type uu___332))
       (HasType @x1 (FStar.Fin.equivalence_relation uu___332 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___332 @x0))
       (HasType @x3 (Tm_refine_e0453c0748898eb91972da1fe9ddeba5 uu___332 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Fin.fst(89,3-93,51); use=FStar.Fin.fst(89,3-93,51)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Fin.fst(88,34-88,35)
          (or
           label_1
           ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Fin.fst(89,3-93,51)
           (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___332 @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(89,3-93,51)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=FStar.Fin.fst(88,10-88,39); use=FStar.Fin.fst(89,3-93,51)
               (or
                label_3
                ;; def=FStar.Fin.fst(88,10-88,39); use=FStar.Fin.fst(89,3-93,51)
                (Valid
                 ;; def=FStar.Fin.fst(88,10-88,39); use=FStar.Fin.fst(89,3-93,51)
                 (FStar.Fin.contains_eq
                  uu___332
                  @x0
                  @x1
                  (FStar.Seq.Properties.tail uu___332 @x0 @x2)
                  @x3))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(89,3-93,51)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(89,3-93,51)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(89,3-93,51)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Fin.fst(89,3-93,51)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(89,3-93,51)
          (and
           ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Fin.fst(89,19-89,20)
           (or
            label_4
            ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.Fin.fst(89,19-89,20)
            (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___332 @x0 @x2)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(89,3-93,51)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (FStar.Seq.Base.seq uu___332 @x0))
               ;; def=FStar.Seq.Properties.fsti(42,20-42,21); use=FStar.Fin.fst(89,3-93,51)
               (= @x2 @x5))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(89,3-93,51)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 (FStar.Seq.Base.seq uu___332 @x0))
                  ;; def=FStar.Fin.fst(89,8-89,20); use=FStar.Fin.fst(89,8-89,20)
                  (= (FStar.Seq.Properties.tail uu___332 @x0 @x2) @x6))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(90,4-90,17)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Prims.unit)
                     ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Fin.fst(90,4-90,17)
                     (=
                      (Tm_abs_2671dd9dc62598abfea2ecf296ac7227 uu___332 @x0 @x1)
                      (ApplyTT (ApplyTT (FStar.Fin.contains_eq@tok uu___332) @x0) @x1)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(89,3-93,51)
                    (and
                     ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Fin.fst(91,22-91,64)
                     (or
                      label_5
                      ;; def=FStar.Classical.Sugar.fsti(66,21-66,40); use=FStar.Fin.fst(91,22-91,64)
                      (exists ((@x8 Term))
                       (! (and
                         (HasType @x8 (FStar.Fin.under (FStar.Seq.Base.length uu___332 @x0 @x2)))
                         ;; def=FStar.Fin.fst(91,46-91,64); use=FStar.Fin.fst(91,46-91,64)
                         (BoxBool_proj_0
                          (ApplyTT (ApplyTT @x1 @x3) (FStar.Seq.Base.index uu___332 @x0 @x2 @x8))))
                        :qid @query.7)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(89,3-93,51)
                     (forall ((@x8 Term))
                      (! (implies
                        (HasType @x8 Prims.unit)
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(89,3-93,51)
                        (and
                         ;; def=FStar.Fin.fst(89,3-93,51); use=FStar.Fin.fst(89,3-93,51)
                         (forall ((@x9 Term) (@x10 Term))
                          (! (implies
                            (and
                             (HasType @x9 (FStar.Fin.under (FStar.Seq.Base.length uu___332 @x0 @x2)))
                             (HasType
                              @x10
                              (Prims.squash
                               (Prims.b2t
                                (ApplyTT
                                 (ApplyTT @x1 @x3)
                                 (FStar.Seq.Base.index uu___332 @x0 @x2 @x9))))))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.Fin.fst(93,12-93,51)
                            (and
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(93,45-93,50)
                             (or
                              label_6
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Fin.fst(93,45-93,50)
                              (>=
                               (BoxInt_proj_0 (Prims.op_Subtraction @x9 (BoxInt 1)))
                               (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(93,45-93,50)
                             (or
                              label_7
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fst(93,45-93,50)
                              (<
                               (BoxInt_proj_0 (Prims.op_Subtraction @x9 (BoxInt 1)))
                               (BoxInt_proj_0 (FStar.Seq.Base.length uu___332 @x0 @x6))))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.Fin.fst(93,12-93,51)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x11
                                  (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___332 @x0 @x6))
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.Fin.fst(93,12-93,51)
                                 (= @x11 (Prims.op_Subtraction @x9 (BoxInt 1))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(93,12-93,51)
                                (forall ((@x12 Term))
                                 (! (implies
                                   (and
                                    (HasType @x12 @x0)
                                    ;; def=Prims.fst(160,48-160,49); use=FStar.Fin.fst(93,12-93,51)
                                    (=
                                     (FStar.Seq.Base.index
                                      uu___332
                                      @x0
                                      @x6
                                      (Prims.op_Subtraction @x9 (BoxInt 1)))
                                     @x12))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(93,12-93,51)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType @x13 Prims.prop)
                                       ;; def=Prims.fst(620,13-620,14); use=FStar.Fin.fst(93,12-93,51)
                                       (=
                                        (Prims.eq2
                                         uu___332
                                         @x0
                                         (FStar.Seq.Base.index uu___332 @x0 @x2 @x9)
                                         (FStar.Seq.Base.index
                                          uu___332
                                          @x0
                                          @x6
                                          (Prims.op_Subtraction @x9 (BoxInt 1))))
                                        @x13))
                                      ;; def=Prims.fst(409,29-409,97); use=FStar.Fin.fst(93,12-93,18)
                                      (and
                                       ;; def=FStar.Fin.fst(93,19-93,51); use=FStar.Fin.fst(93,12-93,18)
                                       (or
                                        label_8
                                        ;; def=FStar.Fin.fst(93,19-93,51); use=FStar.Fin.fst(93,12-93,18)
                                        (=
                                         (FStar.Seq.Base.index uu___332 @x0 @x2 @x9)
                                         (FStar.Seq.Base.index
                                          uu___332
                                          @x0
                                          @x6
                                          (Prims.op_Subtraction @x9 (BoxInt 1)))))
                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Fin.fst(93,12-93,18)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (and
                                           (HasType @x14 Prims.unit)
                                           ;; def=FStar.Fin.fst(93,19-93,51); use=FStar.Fin.fst(93,12-93,18)
                                           (=
                                            (FStar.Seq.Base.index uu___332 @x0 @x2 @x9)
                                            (FStar.Seq.Base.index
                                             uu___332
                                             @x0
                                             @x6
                                             (Prims.op_Subtraction @x9 (BoxInt 1)))))
                                          ;; def=FStar.Fin.fst(92,12-92,62); use=FStar.Fin.fst(93,12-93,51)
                                          (or
                                           label_9
                                           ;; def=FStar.Fin.fst(92,12-92,62); use=FStar.Fin.fst(93,12-93,51)
                                           (exists ((@x15 Term))
                                            (! (and
                                              (HasType
                                               @x15
                                               (FStar.Fin.under
                                                (FStar.Seq.Base.length uu___332 @x0 @x6)))
                                              ;; def=FStar.Fin.fst(92,44-92,62); use=FStar.Fin.fst(93,12-93,51)
                                              (BoxBool_proj_0
                                               (ApplyTT
                                                (ApplyTT @x1 @x3)
                                                (FStar.Seq.Base.index uu___332 @x0 @x6 @x15))))
                                             :qid @query.14))))
                                         :qid @query.13))))
                                     :qid @query.12)))
                                  :qid @query.11)))
                               :qid @query.10))))
                           :qid @query.9))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(89,3-93,51)
                         (forall ((@x9 Term))
                          (! (implies
                            (HasType
                             @x9
                             (Tm_arrow_e62e1b28ac03fcffe71d049fa2269a26 uu___332 @x0 @x2 @x1 @x3 @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(89,3-93,51)
                            (forall ((@x10 Term))
                             (! (implies
                               (HasType
                                @x10
                                (Tm_refine_e5b2b82e486931a6db1a74e7860d2220 uu___332 @x0 @x6 @x1 @x3))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Fin.fst(89,3-93,51)
                               (forall ((@x11 Term))
                                (! (implies
                                  (HasType
                                   @x11
                                   (Tm_refine_e5b2b82e486931a6db1a74e7860d2220
                                    uu___332
                                    @x0
                                    @x6
                                    @x1
                                    @x3))
                                  ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(89,3-93,51)
                                  (Valid
                                   ;; def=Prims.fst(419,90-419,102); use=FStar.Fin.fst(89,3-93,51)
                                   (ApplyTT @x4 @x11)))
                                 :qid @query.17)))
                              :qid @query.16)))
                           :qid @query.15))))
                       :qid @query.8))))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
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

; QUERY ID: (FStar.Fin.tail_contains_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___332 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (eq: FStar.Fin.equivalence_relation a) (s: FStar.Seq.Base.seq a).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (x: a). FStar.Fin.contains_eq eq s x ==> FStar.Seq.Base.length s > 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let tail_contains_eq’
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
       (HasType @x0 (Tm_type uu___332))
       (HasType @x1 (FStar.Fin.equivalence_relation uu___332 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___332 @x0)))
      ;; def=FStar.Fin.fst(89,3-93,51); use=FStar.Fin.fst(89,3-93,51)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 @x0)
          ;; def=FStar.Fin.fst(87,31-87,49); use=FStar.Fin.fst(89,3-93,51)
          (Valid
           ;; def=FStar.Fin.fst(87,31-87,49); use=FStar.Fin.fst(89,3-93,51)
           (FStar.Fin.contains_eq uu___332 @x0 @x1 @x2 @x3)))
         ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Fin.fst(87,68-87,69)
         (or
          label_1
          ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Fin.fst(89,3-93,51)
          (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___332 @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Fin.tail_contains_eq, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_9bb7bfdf2433e90e07da1249a28af829 (Universe Term Term Term) Term)
; haseq for Tm_refine_9bb7bfdf2433e90e07da1249a28af829
;;; Fact-ids: Name FStar.Fin.items_of; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(137,4-137,30); use=FStar.Fin.fsti(137,4-137,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_9bb7bfdf2433e90e07da1249a28af829 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_9bb7bfdf2433e90e07da1249a28af829 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9bb7bfdf2433e90e07da1249a28af829))
  :named haseqTm_refine_9bb7bfdf2433e90e07da1249a28af829))
; refinement_interpretation
;;; Fact-ids: Name FStar.Fin.items_of; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(137,4-137,30); use=FStar.Fin.fsti(137,4-137,30)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9bb7bfdf2433e90e07da1249a28af829 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.Fin.fsti(137,10-137,28); use=FStar.Fin.fsti(137,10-137,28)
      (Valid
       ;; def=FStar.Fin.fsti(137,10-137,28); use=FStar.Fin.fsti(137,10-137,28)
       (FStar.Fin.contains_eq @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9bb7bfdf2433e90e07da1249a28af829 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9bb7bfdf2433e90e07da1249a28af829))
  :named refinement_interpretation_Tm_refine_9bb7bfdf2433e90e07da1249a28af829))
; refinement kinding
;;; Fact-ids: Name FStar.Fin.items_of; Namespace FStar.Fin
(assert
 (! ;; def=FStar.Fin.fsti(137,4-137,30); use=FStar.Fin.fsti(137,4-137,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9bb7bfdf2433e90e07da1249a28af829 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_9bb7bfdf2433e90e07da1249a28af829 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_9bb7bfdf2433e90e07da1249a28af829))
  :named refinement_kinding_Tm_refine_9bb7bfdf2433e90e07da1249a28af829))
(push) ;; push{1
; universe local constant
(declare-fun uu___97 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (eq: FStar.Fin.equivalence_relation a)
;   (s: FStar.Seq.Base.seq a)
;   (x: a{FStar.Fin.contains_eq eq s x}).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (i: Prims.nat).
;     i < FStar.Seq.Base.length s /\ eq x (FStar.Seq.Base.index s i) ==>
;     (forall (j: FStar.Fin.under i).
;         (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Seq.Base.length s} got type under i *)
;         j < i ==> j < FStar.Seq.Base.length s)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Fin.find_eq’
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
   ;; def=FStar.Fin.fsti(142,0-145,63); use=FStar.Fin.fsti(142,0-145,63)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___97))
       (HasType @x1 (FStar.Fin.equivalence_relation uu___97 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___97 @x0))
       (HasType @x3 (Tm_refine_9bb7bfdf2433e90e07da1249a28af829 uu___97 @x0 @x1 @x2)))
      ;; def=FStar.Fin.fsti(142,16-145,63); use=FStar.Fin.fsti(142,16-145,63)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 Prims.nat)
          ;; def=FStar.Fin.fsti(143,14-143,30); use=FStar.Fin.fsti(143,14-143,30)
          (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Seq.Base.length uu___97 @x0 @x2)))
          ;; def=FStar.Fin.fsti(144,13-144,33); use=FStar.Fin.fsti(144,13-144,33)
          (BoxBool_proj_0 (ApplyTT (ApplyTT @x1 @x3) (FStar.Seq.Base.index uu___97 @x0 @x2 @x4))))
         ;; def=FStar.Fin.fsti(143,14-145,60); use=FStar.Fin.fsti(143,14-145,60)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Fin.under @x4))
             ;; def=FStar.Fin.fsti(46,27-46,30); use=FStar.Fin.fsti(145,57-145,58)
             (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x4)))
            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fsti(145,57-145,58)
            (or
             label_1
             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Fin.fsti(145,57-145,58)
             (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___97 @x0 @x2)))))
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

; QUERY ID: (FStar.Fin.find_eq, 1)
; STATUS: unsat
