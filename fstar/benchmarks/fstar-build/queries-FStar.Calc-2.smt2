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
(declare-fun FStar.Calc.CalcRefl (Universe Term Term) Term)
; Projector
(declare-fun FStar.Calc.CalcRefl_@0 (Term) Universe)
; Projector
(declare-fun FStar.Calc.CalcRefl_@a (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcRefl_@x (Term) Term)
; Constructor
(declare-fun FStar.Calc.CalcStep (Universe Term Term Term Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@0 (Term) Universe)
; Projector
(declare-fun FStar.Calc.CalcStep_@_5 (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@_6 (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@a (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@p (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@rs (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@x (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@y (Term) Term)
; Projector
(declare-fun FStar.Calc.CalcStep_@z (Term) Term)
; Constructor
(declare-fun FStar.Calc.calc_chain (Universe Term Term Term Term) Term)
; token
(declare-fun FStar.Calc.calc_chain@tok (Universe) Term)
(declare-fun FStar.Calc.calc_chain_related (Universe Term Term Term Term) Term)
(declare-fun FStar.Calc.calc_pack (Universe Term Term Term Term) Term)
(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
(declare-fun FStar.Nonempty.nonempty_elim (Universe Term) Term)
(declare-fun FStar.Nonempty.nonempty_elim_ (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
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
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: unit -> squash (calc_pack rs x y)
(declare-fun Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526 (Universe Term Term Term Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 (Universe) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Calc.CalcRefl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Calc.CalcRefl
    (FStar.Calc.CalcRefl_@0 __@x0)
    (FStar.Calc.CalcRefl_@a __@x0)
    (FStar.Calc.CalcRefl_@x __@x0)))))
; Discriminator definition
(define-fun is-FStar.Calc.CalcStep ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 127)
  (=
   __@x0
   (FStar.Calc.CalcStep
    (FStar.Calc.CalcStep_@0 __@x0)
    (FStar.Calc.CalcStep_@a __@x0)
    (FStar.Calc.CalcStep_@rs __@x0)
    (FStar.Calc.CalcStep_@p __@x0)
    (FStar.Calc.CalcStep_@x __@x0)
    (FStar.Calc.CalcStep_@y __@x0)
    (FStar.Calc.CalcStep_@z __@x0)
    (FStar.Calc.CalcStep_@_5 __@x0)
    (FStar.Calc.CalcStep_@_6 __@x0)))))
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
; interpretation_Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526
;;; Fact-ids: Name FStar.Calc.calc_step; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Calc.fst(55,4-55,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Calc.fst(55,4-55,13)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 Prims.unit)
         (HasType (ApplyTT @x0 @x6) (Prims.squash (FStar.Calc.calc_pack @u1 @x2 @x3 @x4 @x5))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Calc_interpretation_Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.Calc_interpretation_Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526))
  :named FStar.Calc_interpretation_Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 119 (Term_constr_id (FStar.Calc.CalcRefl @u0 @x1 @x2)))
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Calc.CalcRefl))
  :named constructor_distinct_FStar.Calc.CalcRefl))
; Constructor distinct
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= 127 (Term_constr_id (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Calc.CalcStep))
  :named constructor_distinct_FStar.Calc.CalcStep))
; Constructor distinct
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 112 (Term_constr_id (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Calc.calc_chain))
  :named constructor_distinct_FStar.Calc.calc_chain))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcRefl @u1 @x2 @x3)
      (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7))
     (and
      (= @x3 @x7)
      (= @x3 @x6)
      (= (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x4)) @x5)
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcRefl @u1 @x2 @x3)
       (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7)))
    :qid data_elim_FStar.Calc.CalcRefl))
  :named data_elim_FStar.Calc.CalcRefl))
; data constructor typing elim
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13))
     (and
      (= @x7 @x13)
      (= @x5 @x12)
      (= (Prims.Cons @u1 (FStar.Preorder.relation @u1 @x10) @x4 @x3) @x11)
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Prims.list @u1 (FStar.Preorder.relation @u1 @x10)))
      (HasTypeFuel @u0 @x4 (FStar.Preorder.relation @u1 @x10))
      (HasTypeFuel @u0 @x5 @x10)
      (HasTypeFuel @u0 @x6 @x10)
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 (FStar.Calc.calc_chain @u1 @x10 @x3 @x5 @x6))
      (HasTypeFuel @u0 @x9 (Prims.squash (ApplyTT (ApplyTT @x4 @x6) @x7)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13)))
    :qid data_elim_FStar.Calc.CalcStep))
  :named data_elim_FStar.Calc.CalcStep))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (= (Prims.Nil @u1 (FStar.Preorder.relation @u1 @x2)) @x4)
      (= @x3 @x5)
      (= @x3 @x6))
     (HasTypeFuel @u0 (FStar.Calc.CalcRefl @u1 @x2 @x3) (FStar.Calc.calc_chain @u1 @x2 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel @u0 (FStar.Calc.CalcRefl @u1 @x2 @x3) (FStar.Calc.calc_chain @u1 @x2 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Calc.CalcRefl@tok))
  :named data_typing_intro_FStar.Calc.CalcRefl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Prims.list @u1 (FStar.Preorder.relation @u1 @x2)))
      (HasTypeFuel @u0 @x4 (FStar.Preorder.relation @u1 @x2))
      (HasTypeFuel @u0 @x5 @x2)
      (HasTypeFuel @u0 @x6 @x2)
      (HasTypeFuel @u0 @x7 @x2)
      (HasTypeFuel @u0 @x8 (FStar.Calc.calc_chain @u1 @x2 @x3 @x5 @x6))
      (HasTypeFuel @u0 @x9 (Prims.squash (ApplyTT (ApplyTT @x4 @x6) @x7)))
      (= (Prims.Cons @u1 (FStar.Preorder.relation @u1 @x2) @x4 @x3) @x10)
      (= @x5 @x11)
      (= @x7 @x12))
     (HasTypeFuel
      @u0
      (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Calc.calc_chain @u1 @x2 @x10 @x11 @x12)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Calc.calc_chain @u1 @x2 @x10 @x11 @x12)))
    :qid data_typing_intro_FStar.Calc.CalcStep@tok))
  :named data_typing_intro_FStar.Calc.CalcStep@tok))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Calc.calc_pack
;;; Fact-ids: Name FStar.Calc.calc_pack; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(41,4-41,13); use=FStar.Calc.fst(41,4-41,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4)
     (FStar.Nonempty.nonempty @u0 (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Calc.calc_pack))
  :named equation_FStar.Calc.calc_pack))
; Equation for FStar.Nonempty.nonempty_elim'
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim'; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(25,4-25,18); use=FStar.Nonempty.fsti(25,4-25,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Nonempty.nonempty_elim_ @u0 @x1 @x2) (FStar.Nonempty.nonempty_elim @u0 @x1))
    :pattern ((FStar.Nonempty.nonempty_elim_ @u0 @x1 @x2))
    :qid equation_FStar.Nonempty.nonempty_elim_))
  :named equation_FStar.Nonempty.nonempty_elim_))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! (forall ((@u0 Universe))
   (! (= 113 (Term_constr_id (FStar.Calc.calc_chain@tok @u0)))
    :pattern ((FStar.Calc.calc_chain@tok @u0))
    :qid fresh_token_FStar.Calc.calc_chain@tok))
  :named fresh_token_FStar.Calc.calc_chain@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Calc.calc_chain @u2 @x3 @x4 @x5 @x6))
     (or
      (and
       (is-FStar.Calc.CalcRefl @x1)
       (= @u2 (FStar.Calc.CalcRefl_@0 @x1))
       (= @x3 (FStar.Calc.CalcRefl_@a @x1))
       (=
        @x4
        (Prims.Nil (U_unif 4) (FStar.Preorder.relation (U_unif 4) (FStar.Calc.CalcRefl_@a @x1))))
       (= @x5 (FStar.Calc.CalcRefl_@x @x1))
       (= @x6 (FStar.Calc.CalcRefl_@x @x1)))
      (and
       (is-FStar.Calc.CalcStep @x1)
       (= @u2 (FStar.Calc.CalcStep_@0 @x1))
       (= @x3 (FStar.Calc.CalcStep_@a @x1))
       (=
        @x4
        (Prims.Cons
         (U_unif 7)
         (FStar.Preorder.relation (U_unif 7) (FStar.Calc.CalcStep_@a @x1))
         (FStar.Calc.CalcStep_@p @x1)
         (FStar.Calc.CalcStep_@rs @x1)))
       (= @x5 (FStar.Calc.CalcStep_@x @x1))
       (= @x6 (FStar.Calc.CalcStep_@z @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Calc.calc_chain @u2 @x3 @x4 @x5 @x6)))
    :qid fuel_guarded_inversion_FStar.Calc.calc_chain))
  :named fuel_guarded_inversion_FStar.Calc.calc_chain))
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
; haseq for Tm_refine_c30d2f9420b3c7338e3f495ba85ace23
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ @u0) (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0)))
     (Valid (Prims.hasEq (U_succ @u0) (Tm_type @u0))))
    :pattern ((Valid (Prims.hasEq (U_succ @u0) (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0))))
    :qid haseqTm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named haseqTm_refine_c30d2f9420b3c7338e3f495ba85ace23))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! (and
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Calc.calc_chain@tok @u0))
     :pattern ((FStar.Calc.calc_chain@tok @u0))
     :qid kinding_FStar.Calc.calc_chain@tok))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1))
     :qid kinding_FStar.Calc.calc_chain@tok.1))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2))
     :pattern ((ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2))
     :qid kinding_FStar.Calc.calc_chain@tok.2))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3))
     :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3))
     :qid kinding_FStar.Calc.calc_chain@tok.3))
   ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x1 (Tm_type @u0))
       (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
       (HasType @x3 @x1)
       (HasType @x4 @x1))
      (HasType (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
     :pattern ((FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
     :qid kinding_FStar.Calc.calc_chain@tok.4)))
  :named kinding_FStar.Calc.calc_chain@tok))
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
; kinding_Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526
;;; Fact-ids: Name FStar.Calc.calc_step; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.Calc.fst(55,4-55,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526))
  :named kinding_Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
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
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Calc.CalcRefl_@0 (FStar.Calc.CalcRefl @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid projection_inverse_FStar.Calc.CalcRefl_@0))
  :named projection_inverse_FStar.Calc.CalcRefl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Calc.CalcRefl_@a (FStar.Calc.CalcRefl @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid projection_inverse_FStar.Calc.CalcRefl_@a))
  :named projection_inverse_FStar.Calc.CalcRefl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Calc.CalcRefl_@x (FStar.Calc.CalcRefl @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Calc.CalcRefl @u0 @x1 @x2))
    :qid projection_inverse_FStar.Calc.CalcRefl_@x))
  :named projection_inverse_FStar.Calc.CalcRefl_@x))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@0 (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @u0)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@0))
  :named projection_inverse_FStar.Calc.CalcStep_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@_5 (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x7)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@_5))
  :named projection_inverse_FStar.Calc.CalcStep_@_5))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@_6 (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x8)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@_6))
  :named projection_inverse_FStar.Calc.CalcStep_@_6))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@a (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x1)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@a))
  :named projection_inverse_FStar.Calc.CalcStep_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@p (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x3)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@p))
  :named projection_inverse_FStar.Calc.CalcStep_@p))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@rs (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x2)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@rs))
  :named projection_inverse_FStar.Calc.CalcStep_@rs))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@x (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x4)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@x))
  :named projection_inverse_FStar.Calc.CalcStep_@x))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@y (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x5)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@y))
  :named projection_inverse_FStar.Calc.CalcStep_@y))
; Projection inverse
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
   (! (= (FStar.Calc.CalcStep_@z (FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)) @x6)
    :pattern ((FStar.Calc.CalcStep @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Calc.CalcStep_@z))
  :named projection_inverse_FStar.Calc.CalcStep_@z))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type @u2))
      ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.Nonempty.fsti(23,29-23,39)
      (Valid
       ;; def=FStar.Nonempty.fsti(23,29-23,39); use=FStar.Nonempty.fsti(23,29-23,39)
       (FStar.Nonempty.nonempty @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u2)))
    :qid refinement_interpretation_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named refinement_interpretation_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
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
; refinement kinding
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,18-23,42); use=FStar.Nonempty.fsti(23,18-23,42)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0) (Tm_type (U_succ @u0))))
    :qid refinement_kinding_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
  :named refinement_kinding_Tm_refine_c30d2f9420b3c7338e3f495ba85ace23))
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
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(27,4-27,12); use=FStar.Calc.fst(27,4-27,12)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcRefl @u1 @x2 @x3)
      (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7))
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x3 (FStar.Calc.CalcRefl @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcRefl @u1 @x2 @x3)
       (FStar.Calc.calc_chain @u1 @x4 @x5 @x6 @x7)))
    :qid subterm_ordering_FStar.Calc.CalcRefl))
  :named subterm_ordering_FStar.Calc.CalcRefl))
; subterm ordering
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(28,4-28,12); use=FStar.Calc.fst(28,4-28,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Calc.CalcStep @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Calc.calc_chain @u1 @x10 @x11 @x12 @x13)))
    :qid subterm_ordering_FStar.Calc.CalcStep))
  :named subterm_ordering_FStar.Calc.CalcStep))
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
; name-token correspondence
;;; Fact-ids: Name FStar.Calc.calc_chain; Namespace FStar.Calc; Name FStar.Calc.CalcRefl; Namespace FStar.Calc; Name FStar.Calc.CalcStep; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(26,5-26,15); use=FStar.Calc.fst(26,5-26,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3) @x4)
     (FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Calc.calc_chain@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Calc.calc_chain @u0 @x1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Calc.calc_chain@tok))
  :named token_correspondence_FStar.Calc.calc_chain@tok))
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
;;; Fact-ids: Name FStar.Calc.calc_chain_related; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(33,8-33,26); use=FStar.Calc.fsti(33,8-33,26)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Calc.calc_chain_related @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Calc.calc_chain_related @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Calc.calc_chain_related))
  :named typing_FStar.Calc.calc_chain_related))
; free var typing
;;; Fact-ids: Name FStar.Calc.calc_pack; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fst(41,4-41,13); use=FStar.Calc.fst(41,4-41,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Calc.calc_pack))
  :named typing_FStar.Calc.calc_pack))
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
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(23,4-23,17); use=FStar.Nonempty.fsti(23,4-23,17)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_refine_c30d2f9420b3c7338e3f495ba85ace23 @u0))
     (HasType (FStar.Nonempty.nonempty_elim @u0 @x1) @x1))
    :pattern ((FStar.Nonempty.nonempty_elim @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty_elim))
  :named typing_FStar.Nonempty.nonempty_elim))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty_elim'; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(25,4-25,18); use=FStar.Nonempty.fsti(25,4-25,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.squash (FStar.Nonempty.nonempty @u0 @x1))))
     (HasType (FStar.Nonempty.nonempty_elim_ @u0 @x1 @x2) @x1))
    :pattern ((FStar.Nonempty.nonempty_elim_ @u0 @x1 @x2))
    :qid typing_FStar.Nonempty.nonempty_elim_))
  :named typing_FStar.Nonempty.nonempty_elim_))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
(declare-fun uu___136 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


(declare-fun Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 (Term Universe Term Term Term) Term)
; typing_Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3))
  :named typing_Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3))
; interpretation_Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.Calc.calc_chain_related @u2 @x1 (Prims.Cons_@tl @x3) @x4 @x0)
      (ApplyTT (ApplyTT (Prims.Cons_@hd @x3) @x0) @x5)))
    :pattern ((ApplyTT (Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3))
  :named interpretation_Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.Calc.fsti(38,30-38,55); use=FStar.Calc.fsti(38,30-38,55)
        (Valid
         ;; def=FStar.Calc.fsti(38,30-38,55); use=FStar.Calc.fsti(38,30-38,55)
         (FStar.Calc.calc_chain_related @u0 @x1 (Prims.Cons_@tl @x2) @x3 @x5))
        ;; def=FStar.Calc.fsti(38,59-38,65); use=FStar.Calc.fsti(38,59-38,65)
        (Valid
         ;; def=FStar.Calc.fsti(38,59-38,65); use=FStar.Calc.fsti(38,59-38,65)
         (ApplyTT (ApplyTT (Prims.Cons_@hd @x2) @x5) @x4)))
       :qid l_quant_interp_af2c1673647f8fd2960df5a7ce55754e.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_af2c1673647f8fd2960df5a7ce55754e))
  :named l_quant_interp_af2c1673647f8fd2960df5a7ce55754e))



; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.relation a)
;   (x: a)
;   (y: a)
;   (rs: Prims.list (FStar.Preorder.relation a))
;   (pf: (_: Prims.unit -> Prims.squash (FStar.Calc.calc_pack rs x y))).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;       "Could not prove that this calc-chain is compatible"
;       (forall (x: a) (y: a).
;           (match rs with
;             | [] -> x == y
;             | r1 :: rs -> exists (w: a). FStar.Calc.calc_chain_related rs x w /\ r1 w y) ==>
;           p x y) /\ (forall (pure_result: Prims.unit). p x y ==> p pure_result) ==>
;     (forall (b: Prims.prop).
;         (match rs with
;           | [] -> x == y
;           | r1 :: rs -> exists (w: a). FStar.Calc.calc_chain_related rs x w /\ r1 w y) ==
;         b ==>
;         (forall (pure_result: Prims.unit).
;             (match rs with
;               | [] -> x == y
;               | r1 :: rs -> exists (w: a). FStar.Calc.calc_chain_related rs x w /\ r1 w y) ==
;             FStar.Calc.calc_chain_related rs x y ==>
;             (forall (b: FStar.Calc.calc_chain rs x y).
;                 FStar.Nonempty.nonempty_elim' (pf ()) == b ==>
;                 (forall (pure_result: Prims.unit).
;                     FStar.Calc.calc_chain_related rs x y ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let calc_finish’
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
       (HasType @x0 (Tm_type uu___136))
       (HasType @x1 (FStar.Preorder.relation uu___136 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Prims.list uu___136 (FStar.Preorder.relation uu___136 @x0)))
       (HasType @x5 (Tm_arrow_b0fce4769c7a03a6f41f0ed27b7e6526 uu___136 @x0 @x4 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
          ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
          (forall ((@x7 Term) (@x8 Term))
           (! (implies
             (and
              (HasType @x7 @x0)
              (HasType @x8 @x0)
              (let ((@lb9 @x4))
               (ite
                (is-Prims.Nil @lb9)
                ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                (= @x7 @x8)
                (ite
                 (is-Prims.Cons @lb9)
                 ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                 (exists ((@x10 Term))
                  (! (and
                    (HasType @x10 @x0)
                    ;; def=FStar.Calc.fsti(38,30-38,55); use=FStar.Calc.fsti(38,30-38,55)
                    (Valid
                     ;; def=FStar.Calc.fsti(38,30-38,55); use=FStar.Calc.fsti(38,30-38,55)
                     (FStar.Calc.calc_chain_related uu___136 @x0 (Prims.Cons_@tl @lb9) @x7 @x10))
                    ;; def=FStar.Calc.fsti(38,59-38,65); use=FStar.Calc.fsti(38,59-38,65)
                    (Valid
                     ;; def=FStar.Calc.fsti(38,59-38,65); use=FStar.Calc.fsti(38,59-38,65)
                     (ApplyTT (ApplyTT (Prims.Cons_@hd @lb9) @x10) @x8)))
                   :qid @query.3))
                 Unreachable))))
             ;; def=FStar.Calc.fsti(43,50-43,55); use=FStar.Calc.fsti(43,50-43,55)
             (Valid
              ;; def=FStar.Calc.fsti(43,50-43,55); use=FStar.Calc.fsti(43,50-43,55)
              (ApplyTT (ApplyTT @x1 @x7) @x8)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Calc.fst(59,35-64,23)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=FStar.Calc.fsti(83,15-83,22); use=FStar.Calc.fst(59,35-64,23)
              (or
               label_2
               ;; def=FStar.Calc.fsti(83,15-83,22); use=FStar.Calc.fst(59,35-64,23)
               (Valid
                ;; def=FStar.Calc.fsti(83,15-83,22); use=FStar.Calc.fst(59,35-64,23)
                (ApplyTT (ApplyTT @x1 @x2) @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(59,35-64,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(59,35-64,23)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(59,35-64,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(59,35-64,23)
               (ApplyTT @x6 @x7)))
            :qid @query.4)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(59,35-64,23)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 Prims.prop)
             ;; def=FStar.Calc.fst(61,6-61,48); use=FStar.Calc.fst(61,6-61,48)
             (=
              (let ((@lb8 @x4))
               (ite
                (is-Prims.Nil @lb8)
                (Prims.eq2 uu___136 @x0 @x2 @x3)
                (ite
                 (is-Prims.Cons @lb8)
                 (Prims.l_Exists
                  uu___136
                  @x0
                  (Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x0 uu___136 @lb8 @x2 @x3))
                 Tm_unit)))
              @x7))
            ;; def=Prims.fst(409,36-409,97); use=FStar.Calc.fst(62,2-62,11)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 Prims.unit)
                ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Calc.fst(62,2-62,11)
                (=
                 (let ((@lb9 @x4))
                  (ite
                   (is-Prims.Nil @lb9)
                   (Prims.eq2 uu___136 @x0 @x2 @x3)
                   (ite
                    (is-Prims.Cons @lb9)
                    (Prims.l_Exists
                     uu___136
                     @x0
                     (Tm_abs_6981bb1d091a791ecfbad8f29f92fdc3 @x0 uu___136 @lb9 @x2 @x3))
                    Tm_unit)))
                 (FStar.Calc.calc_chain_related uu___136 @x0 @x4 @x2 @x3)))
               ;; def=Prims.fst(381,28-381,49); use=FStar.Calc.fst(59,35-64,23)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 (FStar.Calc.calc_chain uu___136 @x0 @x4 @x2 @x3))
                   ;; def=FStar.Calc.fst(63,6-63,33); use=FStar.Calc.fst(63,6-63,33)
                   (=
                    (FStar.Nonempty.nonempty_elim_
                     uu___136
                     (FStar.Calc.calc_chain uu___136 @x0 @x4 @x2 @x3)
                     (ApplyTT @x5 Tm_unit))
                    @x9))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Calc.fst(64,2-64,17)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 Prims.unit)
                      ;; def=FStar.Calc.fst(33,19-33,46); use=FStar.Calc.fst(64,2-64,17)
                      (Valid
                       ;; def=FStar.Calc.fst(33,19-33,46); use=FStar.Calc.fst(64,2-64,17)
                       (FStar.Calc.calc_chain_related uu___136 @x0 @x4 @x2 @x3)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(64,2-64,17)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Calc.fst(64,2-64,17)
                      (ApplyTT @x6 @x10)))
                    :qid @query.8)))
                 :qid @query.7)))
              :qid @query.6)))
           :qid @query.5)))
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

; QUERY ID: (FStar.Calc.calc_finish, 1)
; STATUS: unsat
