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
(declare-fun FStar.Class.Eq.Raw.Mkdeq (Universe Term Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@a (Term) Term)
; Projector
(declare-fun FStar.Class.Eq.Raw.Mkdeq_@eq (Term) Term)
(declare-fun FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq (Universe Term Term) Term)
(declare-fun FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Class.Eq.Raw.deq (Universe Term) Term)
; token
(declare-fun FStar.Class.Eq.Raw.deq@tok (Universe) Term)
(declare-fun FStar.Class.Eq.Raw.eq_instance_of_eqtype (Term) Term)
(declare-fun FStar.Class.Eq.decides_eq (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.NotAListLiteral@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.SKIP () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.SKIP@base () Term)
; Constructor
(declare-fun FStar.Stubs.Tactics.Common.Stop () Term)
; Constructor base
(declare-fun FStar.Stubs.Tactics.Common.Stop@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 (Term Universe Term) Term)
(declare-fun Tm_abs_b0301ce656b196b9246e1ad588d670eb (Term Universe Term Term) Term)
(declare-fun Tm_abs_e98f4b71ef47e83d53da8f81c925bb67 (Term) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_89658856f370356e96101c71b04a880c (Term Universe) Term)
; projectee: deq a -> _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a (Universe) Term)
; _: a -> _: a -> Prims.bool
(declare-fun Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e (Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Class.Eq.Raw.Mkdeq ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (FStar.Class.Eq.Raw.Mkdeq
    (FStar.Class.Eq.Raw.Mkdeq_@0 __@x0)
    (FStar.Class.Eq.Raw.Mkdeq_@a __@x0)
    (FStar.Class.Eq.Raw.Mkdeq_@eq __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.Eq.eq; Namespace FStar.Class.Eq
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_0591ada2b709942de35a35ba76b2f202))
  :named @kick_partial_app_0591ada2b709942de35a35ba76b2f202))
; interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u1))
     (and
      ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Class.Eq.Raw.deq @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u1)))
    :qid FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
  :named FStar.Class.Eq.Raw_interpretation_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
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
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.NotAListLiteral; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral)
   (= FStar.Stubs.Tactics.Common.NotAListLiteral FStar.Stubs.Tactics.Common.NotAListLiteral@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.NotAListLiteral))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.SKIP; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP)
   (= FStar.Stubs.Tactics.Common.SKIP FStar.Stubs.Tactics.Common.SKIP@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.SKIP))
; Constructor base
;;; Fact-ids: Name FStar.Stubs.Tactics.Common.Stop; Namespace FStar.Stubs.Tactics.Common
(assert
 (! (implies
   (is-FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop)
   (= FStar.Stubs.Tactics.Common.Stop FStar.Stubs.Tactics.Common.Stop@base))
  :named constructor_base_FStar.Stubs.Tactics.Common.Stop))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 110 (Term_constr_id (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)))
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Class.Eq.Raw.Mkdeq))
  :named constructor_distinct_FStar.Class.Eq.Raw.Mkdeq))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Class.Eq.Raw.deq @u0 @x1)))
    :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
    :qid constructor_distinct_FStar.Class.Eq.Raw.deq))
  :named constructor_distinct_FStar.Class.Eq.Raw.deq))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; data constructor typing elim
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
      (FStar.Class.Eq.Raw.deq @u1 @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x4 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
       (FStar.Class.Eq.Raw.deq @u1 @x4)))
    :qid data_elim_FStar.Class.Eq.Raw.Mkdeq))
  :named data_elim_FStar.Class.Eq.Raw.Mkdeq))
; data constructor typing intro
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_89658856f370356e96101c71b04a880c @x2 @u1)))
     (HasTypeFuel @u0 (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3) (FStar.Class.Eq.Raw.deq @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3) (FStar.Class.Eq.Raw.deq @u1 @x2)))
    :qid data_typing_intro_FStar.Class.Eq.Raw.Mkdeq@tok))
  :named data_typing_intro_FStar.Class.Eq.Raw.Mkdeq@tok))
; Equation for FStar.Class.Eq.decides_eq
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(21,4-21,14); use=FStar.Class.Eq.fst(21,4-21,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.Eq.decides_eq @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u0 @x2)))
    :pattern ((FStar.Class.Eq.decides_eq @u0 @x1 @x2))
    :qid defn_equation_FStar.Class.Eq.decides_eq))
  :named defn_equation_FStar.Class.Eq.decides_eq))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Class.Eq.Raw.eq_instance_of_eqtype
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_instance_of_eqtype; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(22,4-22,25); use=FStar.Class.Eq.Raw.fst(22,4-22,25)
  (forall ((@x0 Term))
   (! (=
     (FStar.Class.Eq.Raw.eq_instance_of_eqtype @x0)
     (FStar.Class.Eq.Raw.Mkdeq U_zero @x0 (Tm_abs_e98f4b71ef47e83d53da8f81c925bb67 @x0)))
    :pattern ((FStar.Class.Eq.Raw.eq_instance_of_eqtype @x0))
    :qid equation_FStar.Class.Eq.Raw.eq_instance_of_eqtype))
  :named equation_FStar.Class.Eq.Raw.eq_instance_of_eqtype))
; Equation for FStar.Class.Eq.decides_eq
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(21,4-21,14); use=FStar.Class.Eq.fst(21,4-21,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Class.Eq.decides_eq @u0 @x1 @x2))
     ;; def=FStar.Class.Eq.fst(22,2-22,31); use=FStar.Class.Eq.fst(22,2-22,31)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.Class.Eq.fst(22,14-22,31); use=FStar.Class.Eq.fst(22,14-22,31)
        (iff
         ;; def=FStar.Class.Eq.fst(22,14-22,19); use=FStar.Class.Eq.fst(22,14-22,19)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Class.Eq.fst(22,25-22,31); use=FStar.Class.Eq.fst(22,25-22,31)
         (= @x3 @x4)))
       :qid equation_FStar.Class.Eq.decides_eq.1)))
    :pattern ((FStar.Class.Eq.decides_eq @u0 @x1 @x2))
    :qid equation_FStar.Class.Eq.decides_eq))
  :named equation_FStar.Class.Eq.decides_eq))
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
; fresh token
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Class.Eq.Raw.deq@tok @u0)))
    :pattern ((FStar.Class.Eq.Raw.deq@tok @u0))
    :qid fresh_token_FStar.Class.Eq.Raw.deq@tok))
  :named fresh_token_FStar.Class.Eq.Raw.deq@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Class.Eq.Raw.deq @u2 @x3))
     (and
      (is-FStar.Class.Eq.Raw.Mkdeq @x1)
      (= @u2 (FStar.Class.Eq.Raw.Mkdeq_@0 @x1))
      (= @x3 (FStar.Class.Eq.Raw.Mkdeq_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Class.Eq.Raw.deq @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Class.Eq.Raw.deq))
  :named fuel_guarded_inversion_FStar.Class.Eq.Raw.deq))
; function token typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0)
     (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u0))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0))
    :qid function_token_typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
  :named function_token_typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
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
; interpretation_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
  :named interpretation_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
; interpretation_Tm_abs_b0301ce656b196b9246e1ad588d670eb
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff (Prims.b2t (ApplyTT (ApplyTT @x3 @x4) @x0)) (Prims.eq2 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
  :named interpretation_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
; interpretation_Tm_abs_e98f4b71ef47e83d53da8f81c925bb67
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_instance_of_eqtype; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(23,19-23,24); use=FStar.Class.Eq.Raw.fst(23,19-23,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_e98f4b71ef47e83d53da8f81c925bb67 @x2) @x0) @x1)
     (Prims.op_Equality @x2 @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_e98f4b71ef47e83d53da8f81c925bb67 @x2) @x0) @x1))
    :qid interpretation_Tm_abs_e98f4b71ef47e83d53da8f81c925bb67))
  :named interpretation_Tm_abs_e98f4b71ef47e83d53da8f81c925bb67))
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! (and
   ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Class.Eq.Raw.deq@tok @u0))
     :pattern ((FStar.Class.Eq.Raw.deq@tok @u0))
     :qid kinding_FStar.Class.Eq.Raw.deq@tok))
   ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Class.Eq.Raw.deq @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
     :qid kinding_FStar.Class.Eq.Raw.deq@tok.1)))
  :named kinding_FStar.Class.Eq.Raw.deq@tok))
; kinding_Tm_arrow_89658856f370356e96101c71b04a880c
;;; Fact-ids: Name FStar.List.Tot.Properties.sorted; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(426,17-426,48); use=FStar.List.Tot.Properties.fsti(426,30-426,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_89658856f370356e96101c71b04a880c @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
  :named kinding_Tm_arrow_89658856f370356e96101c71b04a880c))
; kinding_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-19,21); use=FStar.Class.Eq.Raw.fst(18,6-19,21)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
  :named kinding_Tm_arrow_c80496c1eab02862b5acbd3b89a2ec9a))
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
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,2-22,31); use=FStar.Class.Eq.fst(22,2-22,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u0 @x2)))
     ;; def=FStar.Class.Eq.fst(22,2-22,31); use=FStar.Class.Eq.fst(22,2-22,31)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.Class.Eq.fst(22,14-22,31); use=FStar.Class.Eq.fst(22,14-22,31)
        (iff
         ;; def=FStar.Class.Eq.fst(22,14-22,19); use=FStar.Class.Eq.fst(22,14-22,19)
         (BoxBool_proj_0 (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Class.Eq.fst(22,25-22,31); use=FStar.Class.Eq.fst(22,25-22,31)
         (= @x3 @x4)))
       :qid l_quant_interp_24aaef63d57a138f3f5661d0f03f8ed6.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x1 @u0 @x2))))
    :qid l_quant_interp_24aaef63d57a138f3f5661d0f03f8ed6))
  :named l_quant_interp_24aaef63d57a138f3f5661d0f03f8ed6))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(178,16-178,19); use=FStar.Tactics.Effect.fsti(178,22-178,32)
    (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
       (HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 @x2 @x3) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
  :named non_total_function_typing_Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.tac_repr; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(36,14-37,16); use=FStar.Tactics.Effect.fsti(37,2-37,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
  :named non_total_function_typing_Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.Effect.lift_div_tac; Namespace FStar.Tactics.Effect
(assert
 (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.Effect.fsti(138,18-138,48); use=FStar.Tactics.Effect.fsti(138,44-138,57)
    (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.pure_wp @u0 @x1)))
       (HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 @x1 @x2) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
  :named non_total_function_typing_Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; Projector equation
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2) (FStar.Class.Eq.Raw.Mkdeq_@eq @x2))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
    :qid proj_equation_FStar.Class.Eq.Raw.Mkdeq_@eq))
  :named proj_equation_FStar.Class.Eq.Raw.Mkdeq_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@0 (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@0))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@a (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@a))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Class.Eq.Raw.Mkdeq_@eq (FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Class.Eq.Raw.Mkdeq @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@eq))
  :named projection_inverse_FStar.Class.Eq.Raw.Mkdeq_@eq))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
      (FStar.Class.Eq.Raw.deq @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.Eq.Raw.Mkdeq @u1 @x2 @x3)
       (FStar.Class.Eq.Raw.deq @u1 @x4)))
    :qid subterm_ordering_FStar.Class.Eq.Raw.Mkdeq))
  :named subterm_ordering_FStar.Class.Eq.Raw.Mkdeq))
; Name-token correspondence
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0) @x1) @x2)
       (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0) @x1) @x2))
      :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
      :qid token_correspondence_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq.1))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq@tok @u0))
    :qid token_correspondence_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
  :named token_correspondence_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
; name-token correspondence
;;; Fact-ids: Name FStar.Class.Eq.Raw.deq; Namespace FStar.Class.Eq.Raw; Name FStar.Class.Eq.Raw.Mkdeq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(18,6-18,9); use=FStar.Class.Eq.Raw.fst(18,6-18,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1) (FStar.Class.Eq.Raw.deq @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.Eq.Raw.deq@tok @u0) @x1))
    :pattern ((FStar.Class.Eq.Raw.deq @u0 @x1))
    :qid token_correspondence_FStar.Class.Eq.Raw.deq@tok))
  :named token_correspondence_FStar.Class.Eq.Raw.deq@tok))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(19,2-19,4); use=FStar.Class.Eq.Raw.fst(19,2-19,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.Eq.Raw.deq @u0 @x1)))
     (HasType
      (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2)
      (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0)))
    :pattern ((FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
  :named typing_FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_instance_of_eqtype; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(22,4-22,25); use=FStar.Class.Eq.Raw.fst(22,4-22,25)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.eqtype)
     (HasType (FStar.Class.Eq.Raw.eq_instance_of_eqtype @x0) (FStar.Class.Eq.Raw.deq U_zero @x0)))
    :pattern ((FStar.Class.Eq.Raw.eq_instance_of_eqtype @x0))
    :qid typing_FStar.Class.Eq.Raw.eq_instance_of_eqtype))
  :named typing_FStar.Class.Eq.Raw.eq_instance_of_eqtype))
; free var typing
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(21,4-21,14); use=FStar.Class.Eq.fst(21,4-21,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_89658856f370356e96101c71b04a880c @x1 @u0)))
     (HasType (FStar.Class.Eq.decides_eq @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Class.Eq.decides_eq @u0 @x1 @x2))
    :qid typing_FStar.Class.Eq.decides_eq))
  :named typing_FStar.Class.Eq.decides_eq))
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
; typing_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68 @x0 @u1 @x2))
    :qid typing_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
  :named typing_Tm_abs_1827b0b4f8f3510dcbdc5f548905dc68))
; typing_Tm_abs_b0301ce656b196b9246e1ad588d670eb
;;; Fact-ids: Name FStar.Class.Eq.decides_eq; Namespace FStar.Class.Eq
(assert
 (! ;; def=FStar.Class.Eq.fst(22,11-22,31); use=FStar.Class.Eq.fst(22,11-22,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_b0301ce656b196b9246e1ad588d670eb @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_b0301ce656b196b9246e1ad588d670eb @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
  :named typing_Tm_abs_b0301ce656b196b9246e1ad588d670eb))
; typing_Tm_abs_e98f4b71ef47e83d53da8f81c925bb67
;;; Fact-ids: Name FStar.Class.Eq.Raw.eq_instance_of_eqtype; Namespace FStar.Class.Eq.Raw
(assert
 (! ;; def=FStar.Class.Eq.Raw.fst(23,19-23,24); use=FStar.Class.Eq.Raw.fst(23,19-23,24)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_e98f4b71ef47e83d53da8f81c925bb67 @x0)
     (Tm_arrow_c8126b87a2c25bb477df4a7a6b0eea9e @x0))
    :pattern ((Tm_abs_e98f4b71ef47e83d53da8f81c925bb67 @x0))
    :qid typing_Tm_abs_e98f4b71ef47e83d53da8f81c925bb67))
  :named typing_Tm_abs_e98f4b71ef47e83d53da8f81c925bb67))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype) (_: FStar.Class.Eq.Raw.deq a).
;   (* - Could not prove post-condition *)
;   FStar.Class.Eq.decides_eq FStar.Class.Eq.Raw.eq_instance_of_eqtype.eq
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_instance_of_eqtype’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (FStar.Class.Eq.Raw.deq U_zero @x0)))
      ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(37,11-37,13)
      (or
       label_1
       ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(37,11-37,13)
       (Valid
        ;; def=FStar.Class.Eq.fst(26,18-26,37); use=FStar.Class.Eq.fst(37,11-37,13)
        (FStar.Class.Eq.decides_eq
         U_zero
         @x0
         (FStar.Class.Eq.Raw.__proj__Mkdeq__item__eq
          U_zero
          @x0
          (FStar.Class.Eq.Raw.eq_instance_of_eqtype @x0))))))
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

; QUERY ID: (FStar.Class.Eq.eq_instance_of_eqtype, 1)
; STATUS: unsat
