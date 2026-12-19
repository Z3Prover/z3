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
(declare-fun
 FStar.Pervasives.Native.Mktuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_c (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___1
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___2
 (Universe Universe Universe Term Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun Non_total_Tm_arrow_4b10a10c4e205775b9790d6850b1f167 (Term Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_deb2b635ae35cfc6e49efddbf6475ed4 (Term Term Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun PulseCore.PartialNondeterministicHoareStateMonad.ctr () Term)
(declare-fun
 PulseCore.PartialNondeterministicHoareStateMonad.ens_t
 (Universe Universe Term Term)
 Term)
(declare-fun
 PulseCore.PartialNondeterministicHoareStateMonad.pnst
 (Universe Universe Term Term Term Term)
 Term)
(declare-fun
 PulseCore.PartialNondeterministicHoareStateMonad.pnst_
 (Universe Universe Term Term Term Term)
 Term)
(declare-fun PulseCore.PartialNondeterministicHoareStateMonad.req_t (Universe Term) Term)
; _: Prims.nat -> Prims.bool
(declare-fun Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c () Term)
; _: s -> _: a -> _: s -> Prims.prop
(declare-fun Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d (Term Term Universe Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c88c8f7ca4bcd03b27f174070989aafe (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple3 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 153)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple3
    (FStar.Pervasives.Native.Mktuple3_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_3 __@x0)))))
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
; interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4))
     (and
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2) (HasType @x7 @x1))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.2))
      ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x1 @x2 @u3 @u4)))
    :qid PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named PulseCore.HoareStateMonad_interpretation_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
; interpretation_Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.repr; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(32,3-32,14); use=PulseCore.NondeterministicHoareStateMonad.fsti(32,3-32,14)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c)
     (and
      ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(32,3-32,14); use=PulseCore.NondeterministicHoareStateMonad.fsti(32,3-32,14)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.bool))
        :pattern ((ApplyTT @x0 @x1))
        :qid
         PulseCore.NondeterministicHoareStateMonad_interpretation_Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c))
    :qid
     PulseCore.NondeterministicHoareStateMonad_interpretation_Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c))
  :named
   PulseCore.NondeterministicHoareStateMonad_interpretation_Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c))
; Assumption: FStar.Pervasives.Native.tuple3__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (Valid (Prims.hasEq @u0 @x3))
        (Valid (Prims.hasEq @u1 @x4))
        (Valid (Prims.hasEq @u2 @x5)))
       (Valid
        (Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
      :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 153 (Term_constr_id (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple3))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 @x11)
      (HasTypeFuel @u0 @x9 @x12)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple3))
  :named data_elim_FStar.Pervasives.Native.Mktuple3))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x4)
      (HasTypeFuel @u0 @x8 @x5)
      (HasTypeFuel @u0 @x9 @x6))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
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
; Equation for PulseCore.PartialNondeterministicHoareStateMonad.ctr
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.ctr; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! (= PulseCore.PartialNondeterministicHoareStateMonad.ctr Prims.nat)
  :named equation_PulseCore.PartialNondeterministicHoareStateMonad.ctr))
; Equation for PulseCore.PartialNondeterministicHoareStateMonad.ens_t
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.ens_t; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(25,4-25,9); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(25,4-25,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)
     (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x2 @x3 @u0 @u1))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid equation_PulseCore.PartialNondeterministicHoareStateMonad.ens_t))
  :named equation_PulseCore.PartialNondeterministicHoareStateMonad.ens_t))
; Equation for PulseCore.PartialNondeterministicHoareStateMonad.pnst
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.pnst; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,4-33,8); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,4-33,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.PartialNondeterministicHoareStateMonad.pnst @u0 @u1 @x2 @x3 @x4 @x5)
     (Non_total_Tm_arrow_4b10a10c4e205775b9790d6850b1f167 @x2 @x3 @x4 @x5))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.pnst @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.PartialNondeterministicHoareStateMonad.pnst))
  :named equation_PulseCore.PartialNondeterministicHoareStateMonad.pnst))
; Equation for PulseCore.PartialNondeterministicHoareStateMonad.pnst'
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.pnst'; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(23,5-23,10); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(23,5-23,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.PartialNondeterministicHoareStateMonad.pnst_ @u0 @u1 @x2 @x3 @x4 @x5)
     (Non_total_Tm_arrow_deb2b635ae35cfc6e49efddbf6475ed4 @x2 @x4 @x3 @x5))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.pnst_ @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.PartialNondeterministicHoareStateMonad.pnst_))
  :named equation_PulseCore.PartialNondeterministicHoareStateMonad.pnst_))
; Equation for PulseCore.PartialNondeterministicHoareStateMonad.req_t
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.req_t; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(24,4-24,9); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(24,4-24,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x1))
    :qid equation_PulseCore.PartialNondeterministicHoareStateMonad.req_t))
  :named equation_PulseCore.PartialNondeterministicHoareStateMonad.req_t))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (is-FStar.Pervasives.Native.Mktuple3 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple3_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple3_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple3_@2 @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple3_@_a @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple3_@_b @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple3_@_c @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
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
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.ctr; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! (HasType PulseCore.PartialNondeterministicHoareStateMonad.ctr (Tm_type U_zero))
  :named function_token_typing_PulseCore.PartialNondeterministicHoareStateMonad.ctr))
; haseq for Tm_refine_1817f777d5994383ef13cd5575240364
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2))))
    :qid haseqTm_refine_1817f777d5994383ef13cd5575240364))
  :named haseqTm_refine_1817f777d5994383ef13cd5575240364))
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
; haseq for Tm_refine_c88c8f7ca4bcd03b27f174070989aafe
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.repr; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(34,2-36,4); use=PulseCore.NondeterministicHoareStateMonad.fsti(34,2-36,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3 @u0 @u1 U_zero @x4 @x5 Prims.nat))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_c88c8f7ca4bcd03b27f174070989aafe))
  :named haseqTm_refine_c88c8f7ca4bcd03b27f174070989aafe))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.1))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.2))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
      (HasType
       (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.3)))
  :named kinding_FStar.Pervasives.Native.tuple3@tok))
; kinding_Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.repr; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! (HasType Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c (Tm_type U_zero))
  :named kinding_Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c))
; kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d
;;; Fact-ids: Name PulseCore.HoareStateMonad.ens_t; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(20,11-20,49); use=PulseCore.HoareStateMonad.fsti(20,30-20,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
  :named kinding_Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d))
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
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.pnst; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,25-33,57); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,25-33,57)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,25-33,57); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,25-33,57)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (HasType @x4 (PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x2))
        (HasType @x5 (PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)))
       (HasType
        (Non_total_Tm_arrow_4b10a10c4e205775b9790d6850b1f167 @x2 @x3 @x4 @x5)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_4b10a10c4e205775b9790d6850b1f167 @x2 @x3 @x4 @x5)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_4b10a10c4e205775b9790d6850b1f167.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_4b10a10c4e205775b9790d6850b1f167))
  :named non_total_function_typing_Non_total_Tm_arrow_4b10a10c4e205775b9790d6850b1f167))
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.pnst'; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-32,4)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-32,4)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x2))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x4)))
       (HasType
        (Non_total_Tm_arrow_deb2b635ae35cfc6e49efddbf6475ed4 @x2 @x3 @x4 @x5)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_deb2b635ae35cfc6e49efddbf6475ed4 @x2 @x3 @x4 @x5)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_deb2b635ae35cfc6e49efddbf6475ed4.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_deb2b635ae35cfc6e49efddbf6475ed4))
  :named non_total_function_typing_Non_total_Tm_arrow_deb2b635ae35cfc6e49efddbf6475ed4))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_1 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_2 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@0
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_3
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_a
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_b
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_c
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
      (Valid
       ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
       (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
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
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.repr; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(34,2-36,4); use=PulseCore.NondeterministicHoareStateMonad.fsti(34,2-36,4)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 U_zero @x6 @x7 Prims.nat))
      ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(35,4-35,25); use=PulseCore.NondeterministicHoareStateMonad.fsti(35,4-35,25)
      (Valid
       ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(35,4-35,25); use=PulseCore.NondeterministicHoareStateMonad.fsti(35,4-35,25)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u2 @u3 U_zero @x6 @x7 Prims.nat @x1))
        (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u2 @u3 U_zero @x6 @x7 Prims.nat @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_c88c8f7ca4bcd03b27f174070989aafe))
  :named refinement_interpretation_Tm_refine_c88c8f7ca4bcd03b27f174070989aafe))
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
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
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
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.repr; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(34,2-36,4); use=PulseCore.NondeterministicHoareStateMonad.fsti(34,2-36,4)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_c88c8f7ca4bcd03b27f174070989aafe))
  :named refinement_kinding_Tm_refine_c88c8f7ca4bcd03b27f174070989aafe))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple3))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple3))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5)
     (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Pervasives.Native.tuple3@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple3@tok))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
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
; free var typing
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.ctr; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! (HasType PulseCore.PartialNondeterministicHoareStateMonad.ctr (Tm_type U_zero))
  :named typing_PulseCore.PartialNondeterministicHoareStateMonad.ctr))
; free var typing
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.ens_t; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(25,4-25,9); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(25,4-25,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType
      (PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.PartialNondeterministicHoareStateMonad.ens_t))
  :named typing_PulseCore.PartialNondeterministicHoareStateMonad.ens_t))
; free var typing
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.pnst; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,4-33,8); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(33,4-33,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x2))
      (HasType @x5 (PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)))
     (HasType
      (PulseCore.PartialNondeterministicHoareStateMonad.pnst @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_type U_zero)))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.pnst @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.PartialNondeterministicHoareStateMonad.pnst))
  :named typing_PulseCore.PartialNondeterministicHoareStateMonad.pnst))
; free var typing
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.pnst'; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(23,5-23,10); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(23,5-23,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x2))
      (HasType @x5 (PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)))
     (HasType
      (PulseCore.PartialNondeterministicHoareStateMonad.pnst_ @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_type @u0)))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.pnst_ @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.PartialNondeterministicHoareStateMonad.pnst_))
  :named typing_PulseCore.PartialNondeterministicHoareStateMonad.pnst_))
; free var typing
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.req_t; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(24,4-24,9); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(24,4-24,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.PartialNondeterministicHoareStateMonad.req_t @u0 @x1))
    :qid typing_PulseCore.PartialNondeterministicHoareStateMonad.req_t))
  :named typing_PulseCore.PartialNondeterministicHoareStateMonad.req_t))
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
; universe local constant
(declare-fun uu___101 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



(declare-fun Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple3
        @u2
        @u3
        U_zero
        @x6
        @x7
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
      (Valid
       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple3__item___1
          @u2
          @u3
          U_zero
          @x6
          @x7
          PulseCore.PartialNondeterministicHoareStateMonad.ctr
          @x1))
        (FStar.Pervasives.Native.__proj__Mktuple3__item___2
         @u2
         @u3
         U_zero
         @x6
         @x7
         PulseCore.PartialNondeterministicHoareStateMonad.ctr
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; haseq for Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3
        @u0
        @u1
        U_zero
        @x4
        @x5
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))

; Encoding query formula : forall (s: Type)
;   (a: Type)
;   (pre: PulseCore.PartialNondeterministicHoareStateMonad.req_t s)
;   (post: PulseCore.PartialNondeterministicHoareStateMonad.ens_t s a)
;   (f: PulseCore.PartialNondeterministicHoareStateMonad.pnst a pre post)
;   (s0: s{pre s0})
;   (t: (_: Prims.nat -> Prims.bool))
;   (c: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (res: (a & s & Prims.nat){post s0 res._1 res._2})).
;     (forall (any_result: res: (a & s & Prims.nat){post s0 res._1 res._2}). p any_result) ==>
;     (forall (any_result: PulseCore.PartialNondeterministicHoareStateMonad.pnst' a pre post)
;         (any_result:
;         res: (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr){post s0 res._1 res._2}).
;         post s0 any_result._1 any_result._2 ==> post s0 any_result._1 any_result._2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let repr’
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
       (HasType @x0 (Tm_type uu___100))
       (HasType @x1 (Tm_type uu___101))
       (HasType @x2 (PulseCore.PartialNondeterministicHoareStateMonad.req_t uu___100 @x0))
       (HasType
        @x3
        (PulseCore.PartialNondeterministicHoareStateMonad.ens_t uu___100 uu___101 @x0 @x1))
       (HasType
        @x4
        (PulseCore.PartialNondeterministicHoareStateMonad.pnst uu___100 uu___101 @x0 @x1 @x2 @x3))
       (HasType @x5 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___100 @x2 @x0))
       (HasType @x6 Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c)
       (HasType @x7 Prims.nat))
      (forall ((@x8 Term))
       (! (implies
         (and
          (HasType
           @x8
           (Prims.pure_post
            (U_max uu___100 uu___101)
            (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe uu___101 uu___100 @x3 @x5 @x1 @x0)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
          (forall ((@x9 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x9
               (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe uu___101 uu___100 @x3 @x5 @x1 @x0)))
             ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (ApplyTT @x8 @x9)))
            :pattern
             (;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
               (ApplyTT @x8 @x9)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
         (forall ((@x9 Term))
          (! (implies
            (HasType
             @x9
             (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
              uu___100
              uu___101
              @x0
              @x1
              @x2
              @x3))
            ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
            (forall ((@x10 Term))
             (! (implies
               (and
                (HasType
                 @x10
                 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d uu___101 uu___100 @x3 @x5 @x1 @x0))
                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
                (Valid
                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT @x3 @x5)
                   (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                    uu___101
                    uu___100
                    U_zero
                    @x1
                    @x0
                    PulseCore.PartialNondeterministicHoareStateMonad.ctr
                    @x10))
                  (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                   uu___101
                   uu___100
                   U_zero
                   @x1
                   @x0
                   PulseCore.PartialNondeterministicHoareStateMonad.ctr
                   @x10))))
               ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(39,4-39,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
               (or
                label_2
                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(39,4-39,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
                (Valid
                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(39,4-39,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(35,44-35,55)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT @x3 @x5)
                   (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                    uu___101
                    uu___100
                    U_zero
                    @x1
                    @x0
                    Prims.nat
                    @x10))
                  (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                   uu___101
                   uu___100
                   U_zero
                   @x1
                   @x0
                   Prims.nat
                   @x10)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.PartialNondeterministicHoareStateMonad.repr, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.unit () Term)
(declare-fun PulseCore.NondeterministicHoareStateMonad.ens_t (Universe Universe Term Term) Term)
(declare-fun
 PulseCore.NondeterministicHoareStateMonad.nst
 (Universe Universe Term Term Term Term)
 Term)
(declare-fun
 PulseCore.NondeterministicHoareStateMonad.repr
 (Universe Universe Term Term Term Term Term Term Term Term)
 Term)
(declare-fun PulseCore.NondeterministicHoareStateMonad.req_t (Universe Term) Term)
(declare-fun PulseCore.PartialNondeterministicHoareStateMonad.tape () Term)
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for PulseCore.NondeterministicHoareStateMonad.ens_t
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.ens_t; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(21,4-21,9); use=PulseCore.NondeterministicHoareStateMonad.fsti(21,4-21,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.NondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)
     (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x2 @x3 @u0 @u1))
    :pattern ((PulseCore.NondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid equation_PulseCore.NondeterministicHoareStateMonad.ens_t))
  :named equation_PulseCore.NondeterministicHoareStateMonad.ens_t))
; Equation for PulseCore.NondeterministicHoareStateMonad.req_t
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.req_t; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(20,4-20,9); use=PulseCore.NondeterministicHoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (PulseCore.NondeterministicHoareStateMonad.req_t @u0 @x1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((PulseCore.NondeterministicHoareStateMonad.req_t @u0 @x1))
    :qid equation_PulseCore.NondeterministicHoareStateMonad.req_t))
  :named equation_PulseCore.NondeterministicHoareStateMonad.req_t))
; Equation for PulseCore.PartialNondeterministicHoareStateMonad.tape
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.tape; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! (=
   PulseCore.PartialNondeterministicHoareStateMonad.tape
   Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c)
  :named equation_PulseCore.PartialNondeterministicHoareStateMonad.tape))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.tape; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! (HasType PulseCore.PartialNondeterministicHoareStateMonad.tape (Tm_type U_zero))
  :named function_token_typing_PulseCore.PartialNondeterministicHoareStateMonad.tape))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.ens_t; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(21,4-21,9); use=PulseCore.NondeterministicHoareStateMonad.fsti(21,4-21,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
     (HasType
      (PulseCore.NondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.NondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3))
    :qid typing_PulseCore.NondeterministicHoareStateMonad.ens_t))
  :named typing_PulseCore.NondeterministicHoareStateMonad.ens_t))
; free var typing
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.nst; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(23,4-23,7); use=PulseCore.NondeterministicHoareStateMonad.fsti(23,4-23,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.NondeterministicHoareStateMonad.req_t @u0 @x2))
      (HasType @x5 (PulseCore.NondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3)))
     (HasType
      (PulseCore.NondeterministicHoareStateMonad.nst @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_type (U_max @u1 @u0))))
    :pattern ((PulseCore.NondeterministicHoareStateMonad.nst @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.NondeterministicHoareStateMonad.nst))
  :named typing_PulseCore.NondeterministicHoareStateMonad.nst))
; free var typing
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.repr; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(30,4-30,8); use=PulseCore.NondeterministicHoareStateMonad.fsti(30,4-30,8)
  (forall
    ((@u0 Universe)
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
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (PulseCore.NondeterministicHoareStateMonad.req_t @u0 @x2))
      (HasType @x5 (PulseCore.NondeterministicHoareStateMonad.ens_t @u0 @u1 @x2 @x3))
      (HasType @x6 (PulseCore.NondeterministicHoareStateMonad.nst @u0 @u1 @x2 @x3 @x4 @x5))
      (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x4 @x2))
      (HasType @x8 Tm_arrow_67d1eb0e2b2b0432bd883bf79e9b388c)
      (HasType @x9 Prims.nat))
     (HasType
      (PulseCore.NondeterministicHoareStateMonad.repr @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe @u1 @u0 @x5 @x7 @x3 @x2)))
    :pattern
     ((PulseCore.NondeterministicHoareStateMonad.repr @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_PulseCore.NondeterministicHoareStateMonad.repr))
  :named typing_PulseCore.NondeterministicHoareStateMonad.repr))
; free var typing
;;; Fact-ids: Name PulseCore.NondeterministicHoareStateMonad.req_t; Namespace PulseCore.NondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.NondeterministicHoareStateMonad.fsti(20,4-20,9); use=PulseCore.NondeterministicHoareStateMonad.fsti(20,4-20,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.NondeterministicHoareStateMonad.req_t @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.NondeterministicHoareStateMonad.req_t @u0 @x1))
    :qid typing_PulseCore.NondeterministicHoareStateMonad.req_t))
  :named typing_PulseCore.NondeterministicHoareStateMonad.req_t))
; free var typing
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.tape; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! (HasType PulseCore.PartialNondeterministicHoareStateMonad.tape (Tm_type U_zero))
  :named typing_PulseCore.PartialNondeterministicHoareStateMonad.tape))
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
(declare-fun uu___52 () Universe)
; universe local constant
(declare-fun uu___53 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple3
        @u2
        @u3
        U_zero
        @x6
        @x7
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
      (Valid
       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple3__item___1
          @u2
          @u3
          U_zero
          @x6
          @x7
          PulseCore.PartialNondeterministicHoareStateMonad.ctr
          @x1))
        (FStar.Pervasives.Native.__proj__Mktuple3__item___2
         @u2
         @u3
         U_zero
         @x6
         @x7
         PulseCore.PartialNondeterministicHoareStateMonad.ctr
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; haseq for Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3
        @u0
        @u1
        U_zero
        @x4
        @x5
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))


; Encoding query formula : forall (s: Type)
;   (a: Type)
;   (pre: PulseCore.NondeterministicHoareStateMonad.req_t s)
;   (post: PulseCore.NondeterministicHoareStateMonad.ens_t s a)
;   (f: PulseCore.NondeterministicHoareStateMonad.nst a pre post)
;   (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (PulseCore.PartialNondeterministicHoareStateMonad.pnst' a pre post)).
;     (forall (any_result: PulseCore.PartialNondeterministicHoareStateMonad.pnst' a pre post).
;         p any_result) ==>
;     (forall (s0: s{pre s0})
;         (t: PulseCore.PartialNondeterministicHoareStateMonad.tape)
;         (c: PulseCore.PartialNondeterministicHoareStateMonad.ctr).
;         (* - Could not prove post-condition *)
;         forall (p:
;           Prims.pure_post (res:
;               (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr){post s0 res._1 res._2}))
;         .
;           (forall (any_result:
;               res:
;               (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr){post s0 res._1 res._2})
;             .
;               p any_result) ==>
;           (forall (b: res: (a & s & Prims.nat){post s0 res._1 res._2}).
;               PulseCore.NondeterministicHoareStateMonad.repr f s0 t c == b ==>
;               (forall (b: a) (b: s) (b: Prims.nat).
;                   b == (b, b, b) ==> post s0 (b, b, b)._1 (b, b, b)._2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift’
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
       (HasType @x0 (Tm_type uu___52))
       (HasType @x1 (Tm_type uu___53))
       (HasType @x2 (PulseCore.NondeterministicHoareStateMonad.req_t uu___52 @x0))
       (HasType @x3 (PulseCore.NondeterministicHoareStateMonad.ens_t uu___52 uu___53 @x0 @x1))
       (HasType @x4 (PulseCore.NondeterministicHoareStateMonad.nst uu___52 uu___53 @x0 @x1 @x2 @x3))
       (HasType @x5 Prims.unit))
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType
           @x6
           (Prims.pure_post
            uu___52
            (PulseCore.PartialNondeterministicHoareStateMonad.pnst_ uu___52 uu___53 @x0 @x1 @x2 @x3)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
          (forall ((@x7 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x7
               (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
                uu___52
                uu___53
                @x0
                @x1
                @x2
                @x3)))
             ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
         (forall ((@x7 Term) (@x8 Term) (@x9 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_refine_1817f777d5994383ef13cd5575240364 uu___52 @x2 @x0))
             (HasType @x8 PulseCore.PartialNondeterministicHoareStateMonad.tape)
             (HasType @x9 PulseCore.PartialNondeterministicHoareStateMonad.ctr))
            ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
            (forall ((@x10 Term))
             (! (implies
               (and
                (HasType
                 @x10
                 (Prims.pure_post
                  (U_max uu___52 uu___53)
                  (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d uu___53 uu___52 @x3 @x7 @x1 @x0)))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                (forall ((@x11 Term))
                 (! (implies
                   (or
                    label_2
                    (HasType
                     @x11
                     (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d uu___53 uu___52 @x3 @x7 @x1 @x0)))
                   ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                    (ApplyTT @x10 @x11)))
                  :pattern
                   (;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                     (ApplyTT @x10 @x11)))
                  :qid @query.5)))
               ;; def=Prims.fst(381,28-381,49); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
               (forall ((@x11 Term))
                (! (implies
                  (and
                   (HasType
                    @x11
                    (Tm_refine_c88c8f7ca4bcd03b27f174070989aafe uu___53 uu___52 @x3 @x7 @x1 @x0))
                   ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,23-37,52); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,23-37,52)
                   (=
                    (PulseCore.NondeterministicHoareStateMonad.repr
                     uu___52
                     uu___53
                     @x0
                     @x1
                     @x2
                     @x3
                     @x4
                     @x7
                     @x8
                     @x9)
                    @x11))
                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                  (forall ((@x12 Term))
                   (! (implies
                     (HasType @x12 @x1)
                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                     (forall ((@x13 Term))
                      (! (implies
                        (HasType @x13 @x0)
                        ;; def=Prims.fst(381,28-381,49); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,18-37,65)
                        (forall ((@x14 Term))
                         (! (implies
                           (and
                            (HasType @x14 Prims.nat)
                            ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,23-37,32); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,23-37,32)
                            (=
                             @x11
                             (FStar.Pervasives.Native.Mktuple3
                              uu___53
                              uu___52
                              U_zero
                              @x1
                              @x0
                              Prims.nat
                              @x12
                              @x13
                              @x14)))
                           ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,56-37,57)
                           (or
                            label_3
                            ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,56-37,57)
                            (Valid
                             ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(37,56-37,57)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT @x3 @x7)
                               (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                uu___53
                                uu___52
                                U_zero
                                @x1
                                @x0
                                PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                (FStar.Pervasives.Native.Mktuple3
                                 uu___53
                                 uu___52
                                 U_zero
                                 @x1
                                 @x0
                                 PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                 @x12
                                 @x13
                                 @x14)))
                              (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                               uu___53
                               uu___52
                               U_zero
                               @x1
                               @x0
                               PulseCore.PartialNondeterministicHoareStateMonad.ctr
                               (FStar.Pervasives.Native.Mktuple3
                                uu___53
                                uu___52
                                U_zero
                                @x1
                                @x0
                                PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                @x12
                                @x13
                                @x14))))))
                          :qid @query.9)))
                       :qid @query.8)))
                    :qid @query.7)))
                 :qid @query.6)))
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

; QUERY ID: (PulseCore.PartialNondeterministicHoareStateMonad.lift, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Tm_abs_051b38e010a1d586e382b73bc80d93f8 (Term Universe) Term)
(declare-fun Tm_abs_d8508ce2e0dc299d6107584e1322da4f (Term Term Universe Universe Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; interpretation_Tm_abs_051b38e010a1d586e382b73bc80d93f8
;;; Fact-ids: Name FStar.Pervasives.trivial_pure_post; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(134,57-134,61); use=FStar.Pervasives.fsti(134,57-134,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (= (ApplyTT (Tm_abs_051b38e010a1d586e382b73bc80d93f8 @x1 @u2) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_051b38e010a1d586e382b73bc80d93f8 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_051b38e010a1d586e382b73bc80d93f8))
  :named interpretation_Tm_abs_051b38e010a1d586e382b73bc80d93f8))
; interpretation_Tm_abs_d8508ce2e0dc299d6107584e1322da4f
;;; Fact-ids: Name PulseCore.HoareStateMonad.return; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(38,42-38,60); use=PulseCore.HoareStateMonad.fsti(38,42-38,60)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@u5 Universe) (@u6 Universe) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_d8508ce2e0dc299d6107584e1322da4f @x3 @x4 @u5 @u6 @x7) @x0) @x1)
      @x2)
     (Prims.l_and (Prims.eq2 @u6 @x4 @x7 @x1) (Prims.eq2 @u5 @x3 @x0 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_d8508ce2e0dc299d6107584e1322da4f @x3 @x4 @u5 @u6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_d8508ce2e0dc299d6107584e1322da4f))
  :named interpretation_Tm_abs_d8508ce2e0dc299d6107584e1322da4f))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
; typing_Tm_abs_051b38e010a1d586e382b73bc80d93f8
;;; Fact-ids: Name FStar.Pervasives.trivial_pure_post; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(134,57-134,61); use=FStar.Pervasives.fsti(134,57-134,61)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_051b38e010a1d586e382b73bc80d93f8 @x0 @u1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_051b38e010a1d586e382b73bc80d93f8 @x0 @u1))
    :qid typing_Tm_abs_051b38e010a1d586e382b73bc80d93f8))
  :named typing_Tm_abs_051b38e010a1d586e382b73bc80d93f8))
; typing_Tm_abs_d8508ce2e0dc299d6107584e1322da4f
;;; Fact-ids: Name PulseCore.HoareStateMonad.return; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(38,42-38,60); use=PulseCore.HoareStateMonad.fsti(38,42-38,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_d8508ce2e0dc299d6107584e1322da4f @x0 @x1 @u2 @u3 @x4)
     (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_d8508ce2e0dc299d6107584e1322da4f @x0 @x1 @u2 @u3 @x4))
    :qid typing_Tm_abs_d8508ce2e0dc299d6107584e1322da4f))
  :named typing_Tm_abs_d8508ce2e0dc299d6107584e1322da4f))
(push) ;; push{1
; universe local constant
(declare-fun s () Universe)
; universe local constant
(declare-fun a () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)




(declare-fun Tm_refine_770a770fee5c154b702d76ff7bcbba45 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_770a770fee5c154b702d76ff7bcbba45 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_770a770fee5c154b702d76ff7bcbba45 @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_770a770fee5c154b702d76ff7bcbba45))
  :named refinement_kinding_Tm_refine_770a770fee5c154b702d76ff7bcbba45))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_770a770fee5c154b702d76ff7bcbba45 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple3
        @u2
        @u3
        U_zero
        @x5
        @x6
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(48,44-48,50); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
      (=
       @x4
       (FStar.Pervasives.Native.__proj__Mktuple3__item___1
        @u2
        @u3
        U_zero
        @x5
        @x6
        PulseCore.PartialNondeterministicHoareStateMonad.ctr
        @x1))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(48,54-48,62); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
      (=
       @x7
       (FStar.Pervasives.Native.__proj__Mktuple3__item___2
        @u2
        @u3
        U_zero
        @x5
        @x6
        PulseCore.PartialNondeterministicHoareStateMonad.ctr
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_770a770fee5c154b702d76ff7bcbba45 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_770a770fee5c154b702d76ff7bcbba45))
  :named refinement_interpretation_Tm_refine_770a770fee5c154b702d76ff7bcbba45))
; haseq for Tm_refine_770a770fee5c154b702d76ff7bcbba45
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_770a770fee5c154b702d76ff7bcbba45 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3
        @u0
        @u1
        U_zero
        @x3
        @x4
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_770a770fee5c154b702d76ff7bcbba45 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_770a770fee5c154b702d76ff7bcbba45))
  :named haseqTm_refine_770a770fee5c154b702d76ff7bcbba45))





; Encoding query formula : forall (s: Type) (a: Type) (x: a) (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p:
;     Prims.pure_post (PulseCore.PartialNondeterministicHoareStateMonad.pnst' a
;           (fun _ -> Prims.l_True)
;           (fun s0 v s1 -> x == v /\ s0 == s1))).
;     (forall (any_result:
;         PulseCore.PartialNondeterministicHoareStateMonad.pnst' a
;           (fun _ -> Prims.l_True)
;           (fun s0 v s1 -> x == v /\ s0 == s1)).
;         p any_result) ==>
;     (forall (s0: s)
;         (t: PulseCore.PartialNondeterministicHoareStateMonad.tape)
;         (c: PulseCore.PartialNondeterministicHoareStateMonad.ctr).
;         (* - Could not prove post-condition *)
;         forall (p:
;           Prims.pure_post (res:
;               (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                 {x == res._1 /\ s0 == res._2})).
;           (forall (any_result:
;               res:
;               (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                 {x == res._1 /\ s0 == res._2}).
;               p any_result) ==>
;           x == (x, s0, c)._1 /\ s0 == (x, s0, c)._2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let return’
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
       (HasType @x0 (Tm_type s))
       (HasType @x1 (Tm_type a))
       (HasType @x2 @x1)
       (HasType @x3 Prims.unit))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (Prims.pure_post
            s
            (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
             s
             a
             @x0
             @x1
             (Tm_abs_051b38e010a1d586e382b73bc80d93f8 @x0 s)
             (Tm_abs_d8508ce2e0dc299d6107584e1322da4f @x0 @x1 s a @x2))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
          (forall ((@x5 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x5
               (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
                s
                a
                @x0
                @x1
                (Tm_abs_051b38e010a1d586e382b73bc80d93f8 @x0 s)
                (Tm_abs_d8508ce2e0dc299d6107584e1322da4f @x0 @x1 s a @x2))))
             ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
         (forall ((@x5 Term) (@x6 Term) (@x7 Term))
          (! (implies
            (and
             (HasType @x5 @x0)
             (HasType @x6 PulseCore.PartialNondeterministicHoareStateMonad.tape)
             (HasType @x7 PulseCore.PartialNondeterministicHoareStateMonad.ctr))
            ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType
                 @x8
                 (Prims.pure_post
                  (U_max a s)
                  (Tm_refine_770a770fee5c154b702d76ff7bcbba45 a s @x2 @x1 @x0 @x5)))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                (forall ((@x9 Term))
                 (! (implies
                   (or
                    label_2
                    (HasType @x9 (Tm_refine_770a770fee5c154b702d76ff7bcbba45 a s @x2 @x1 @x0 @x5)))
                   ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                    (ApplyTT @x8 @x9)))
                  :pattern
                   (;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                     (ApplyTT @x8 @x9)))
                  :qid @query.5)))
               ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(48,44-48,62); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
               (and
                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(48,44-48,50); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                (or
                 label_3
                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(48,44-48,50); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                 (=
                  @x2
                  (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                   a
                   s
                   U_zero
                   @x1
                   @x0
                   PulseCore.PartialNondeterministicHoareStateMonad.ctr
                   (FStar.Pervasives.Native.Mktuple3
                    a
                    s
                    U_zero
                    @x1
                    @x0
                    PulseCore.PartialNondeterministicHoareStateMonad.ctr
                    @x2
                    @x5
                    @x7))))
                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(48,54-48,62); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                (or
                 label_4
                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(48,54-48,62); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(40,19-40,20)
                 (=
                  @x5
                  (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                   a
                   s
                   U_zero
                   @x1
                   @x0
                   PulseCore.PartialNondeterministicHoareStateMonad.ctr
                   (FStar.Pervasives.Native.Mktuple3
                    a
                    s
                    U_zero
                    @x1
                    @x0
                    PulseCore.PartialNondeterministicHoareStateMonad.ctr
                    @x2
                    @x5
                    @x7))))))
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

; QUERY ID: (PulseCore.PartialNondeterministicHoareStateMonad.return, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun
 Tm_abs_28e0563f5e72fa0180100149994cf45a
 (Term Term Universe Universe Term Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_4e447a3eb508492f332d354bf7103dde
 (Term Universe Term Universe Term Term Term)
 Term)
(declare-fun Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d (Term Universe Term Term Term Term) Term)
(declare-fun
 Tm_abs_d019b87433ef401e86e1dcf6fdc9461e
 (Term Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_e0b99b3218ce6656bff2748053ff688d
 (Term Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_f75e24b73181c96923ef72d2b22f3912
 (Term Universe Universe Term Term Term Term Term Term Term)
 Term)
; interpretation_Tm_abs_28e0563f5e72fa0180100149994cf45a
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(52,18-52,95); use=PulseCore.HoareStateMonad.fsti(52,18-52,95)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@u5 Universe)
     (@u6 Universe)
     (@x7 Term)
     (@u8 Universe)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (=
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (Tm_abs_28e0563f5e72fa0180100149994cf45a @x3 @x4 @u5 @u6 @x7 @u8 @x9 @x10 @x11 @x12)
        @x0)
       @x1)
      @x2)
     (Prims.l_and
      (ApplyTT @x7 @x0)
      (Prims.l_Exists
       @u8
       @x9
       (Tm_abs_f75e24b73181c96923ef72d2b22f3912 @x9 @u8 @u5 @x3 @x10 @x0 @x11 @x12 @x1 @x2))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT
         (Tm_abs_28e0563f5e72fa0180100149994cf45a @x3 @x4 @u5 @u6 @x7 @u8 @x9 @x10 @x11 @x12)
         @x0)
        @x1)
       @x2))
    :qid interpretation_Tm_abs_28e0563f5e72fa0180100149994cf45a))
  :named interpretation_Tm_abs_28e0563f5e72fa0180100149994cf45a))
; interpretation_Tm_abs_4e447a3eb508492f332d354bf7103dde
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(51,13-51,70); use=PulseCore.HoareStateMonad.fsti(51,13-51,70)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_4e447a3eb508492f332d354bf7103dde @x1 @u2 @x3 @u4 @x5 @x6 @x7) @x0)
     (Prims.l_and
      (ApplyTT @x3 @x0)
      (Prims.l_Forall @u4 @x5 (Tm_abs_e0b99b3218ce6656bff2748053ff688d @x5 @u4 @u2 @x1 @x6 @x0 @x7))))
    :pattern ((ApplyTT (Tm_abs_4e447a3eb508492f332d354bf7103dde @x1 @u2 @x3 @u4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_4e447a3eb508492f332d354bf7103dde))
  :named interpretation_Tm_abs_4e447a3eb508492f332d354bf7103dde))
; interpretation_Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(51,35-51,69); use=PulseCore.HoareStateMonad.fsti(51,35-51,69)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp (ApplyTT (ApplyTT (ApplyTT @x3 @x4) @x5) @x0) (ApplyTT (ApplyTT @x6 @x5) @x0)))
    :pattern ((ApplyTT (Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d))
  :named interpretation_Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d))
; interpretation_Tm_abs_d019b87433ef401e86e1dcf6fdc9461e
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(52,40-52,94); use=PulseCore.HoareStateMonad.fsti(52,40-52,94)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (=
     (ApplyTT (Tm_abs_d019b87433ef401e86e1dcf6fdc9461e @x1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9) @x0)
     (Prims.l_and
      (Prims.l_and (ApplyTT (ApplyTT (ApplyTT @x3 @x4) @x5) @x0) (ApplyTT (ApplyTT @x6 @x5) @x0))
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x7 @x5) @x0) @x8) @x9)))
    :pattern
     ((ApplyTT (Tm_abs_d019b87433ef401e86e1dcf6fdc9461e @x1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9) @x0))
    :qid interpretation_Tm_abs_d019b87433ef401e86e1dcf6fdc9461e))
  :named interpretation_Tm_abs_d019b87433ef401e86e1dcf6fdc9461e))
; interpretation_Tm_abs_e0b99b3218ce6656bff2748053ff688d
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(51,35-51,69); use=PulseCore.HoareStateMonad.fsti(51,35-51,69)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_e0b99b3218ce6656bff2748053ff688d @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0)
     (Prims.l_Forall @u3 @x4 (Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d @x4 @u3 @x5 @x6 @x0 @x7)))
    :pattern ((ApplyTT (Tm_abs_e0b99b3218ce6656bff2748053ff688d @x1 @u2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_e0b99b3218ce6656bff2748053ff688d))
  :named interpretation_Tm_abs_e0b99b3218ce6656bff2748053ff688d))
; interpretation_Tm_abs_f75e24b73181c96923ef72d2b22f3912
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(52,40-52,94); use=PulseCore.HoareStateMonad.fsti(52,40-52,94)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (=
     (ApplyTT (Tm_abs_f75e24b73181c96923ef72d2b22f3912 @x1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10) @x0)
     (Prims.l_Exists
      @u3
      @x4
      (Tm_abs_d019b87433ef401e86e1dcf6fdc9461e @x4 @u3 @x5 @x6 @x0 @x7 @x8 @x9 @x10)))
    :pattern
     ((ApplyTT
       (Tm_abs_f75e24b73181c96923ef72d2b22f3912 @x1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       @x0))
    :qid interpretation_Tm_abs_f75e24b73181c96923ef72d2b22f3912))
  :named interpretation_Tm_abs_f75e24b73181c96923ef72d2b22f3912))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(51,25-51,70); use=PulseCore.HoareStateMonad.fsti(51,25-51,70)
  (forall ((@u0 Universe) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_e0b99b3218ce6656bff2748053ff688d @x1 @u0 @u2 @x3 @x4 @x5 @x6)))
     ;; def=PulseCore.HoareStateMonad.fsti(51,25-51,70); use=PulseCore.HoareStateMonad.fsti(51,25-51,70)
     (forall ((@x7 Term) (@x8 Term))
      (! (implies
        (and
         (HasType @x7 @x1)
         (HasType @x8 @x3)
         ;; def=PulseCore.HoareStateMonad.fsti(51,39-51,52); use=PulseCore.HoareStateMonad.fsti(51,39-51,52)
         (Valid
          ;; def=PulseCore.HoareStateMonad.fsti(51,39-51,52); use=PulseCore.HoareStateMonad.fsti(51,39-51,52)
          (ApplyTT (ApplyTT (ApplyTT @x4 @x5) @x7) @x8)))
        ;; def=PulseCore.HoareStateMonad.fsti(51,57-51,69); use=PulseCore.HoareStateMonad.fsti(51,57-51,69)
        (Valid
         ;; def=PulseCore.HoareStateMonad.fsti(51,57-51,69); use=PulseCore.HoareStateMonad.fsti(51,57-51,69)
         (ApplyTT (ApplyTT @x6 @x7) @x8)))
       :qid l_quant_interp_6a50f9405fd5fdd59f8e59032640eb6e.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_e0b99b3218ce6656bff2748053ff688d @x1 @u0 @u2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_6a50f9405fd5fdd59f8e59032640eb6e))
  :named l_quant_interp_6a50f9405fd5fdd59f8e59032640eb6e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(52,30-52,95); use=PulseCore.HoareStateMonad.fsti(52,30-52,95)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (Valid
      (Prims.l_Exists
       @u0
       @x1
       (Tm_abs_f75e24b73181c96923ef72d2b22f3912 @x1 @u0 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
     ;; def=PulseCore.HoareStateMonad.fsti(52,30-52,95); use=PulseCore.HoareStateMonad.fsti(52,30-52,95)
     (exists ((@x10 Term) (@x11 Term))
      (! (and
        (HasType @x10 @x1)
        (HasType @x11 @x3)
        ;; def=PulseCore.HoareStateMonad.fsti(52,44-52,57); use=PulseCore.HoareStateMonad.fsti(52,44-52,57)
        (Valid
         ;; def=PulseCore.HoareStateMonad.fsti(52,44-52,57); use=PulseCore.HoareStateMonad.fsti(52,44-52,57)
         (ApplyTT (ApplyTT (ApplyTT @x4 @x5) @x10) @x11))
        ;; def=PulseCore.HoareStateMonad.fsti(52,61-52,73); use=PulseCore.HoareStateMonad.fsti(52,61-52,73)
        (Valid
         ;; def=PulseCore.HoareStateMonad.fsti(52,61-52,73); use=PulseCore.HoareStateMonad.fsti(52,61-52,73)
         (ApplyTT (ApplyTT @x6 @x10) @x11))
        ;; def=PulseCore.HoareStateMonad.fsti(52,77-52,94); use=PulseCore.HoareStateMonad.fsti(52,77-52,94)
        (Valid
         ;; def=PulseCore.HoareStateMonad.fsti(52,77-52,94); use=PulseCore.HoareStateMonad.fsti(52,77-52,94)
         (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x7 @x10) @x11) @x8) @x9)))
       :qid l_quant_interp_aff531d49f27d7a84be47750d0733858.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        @u0
        @x1
        (Tm_abs_f75e24b73181c96923ef72d2b22f3912 @x1 @u0 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))))
    :qid l_quant_interp_aff531d49f27d7a84be47750d0733858))
  :named l_quant_interp_aff531d49f27d7a84be47750d0733858))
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
; typing_Tm_abs_28e0563f5e72fa0180100149994cf45a
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(52,18-52,95); use=PulseCore.HoareStateMonad.fsti(52,18-52,95)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@u5 Universe)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_28e0563f5e72fa0180100149994cf45a @x0 @x1 @u2 @u3 @x4 @u5 @x6 @x7 @x8 @x9)
     (Tm_arrow_e675bd48f3eb1c6161a5af7c95b08f3d @x0 @x1 @u2 @u3))
    :pattern ((Tm_abs_28e0563f5e72fa0180100149994cf45a @x0 @x1 @u2 @u3 @x4 @u5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_28e0563f5e72fa0180100149994cf45a))
  :named typing_Tm_abs_28e0563f5e72fa0180100149994cf45a))
; typing_Tm_abs_4e447a3eb508492f332d354bf7103dde
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(51,13-51,70); use=PulseCore.HoareStateMonad.fsti(51,13-51,70)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_4e447a3eb508492f332d354bf7103dde @x0 @u1 @x2 @u3 @x4 @x5 @x6)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_4e447a3eb508492f332d354bf7103dde @x0 @u1 @x2 @u3 @x4 @x5 @x6))
    :qid typing_Tm_abs_4e447a3eb508492f332d354bf7103dde))
  :named typing_Tm_abs_4e447a3eb508492f332d354bf7103dde))
; typing_Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(51,35-51,69); use=PulseCore.HoareStateMonad.fsti(51,35-51,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d))
  :named typing_Tm_abs_74755e8b34c33aafa49ae576fd1f8d8d))
; typing_Tm_abs_d019b87433ef401e86e1dcf6fdc9461e
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(52,40-52,94); use=PulseCore.HoareStateMonad.fsti(52,40-52,94)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_abs_d019b87433ef401e86e1dcf6fdc9461e @x0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_d019b87433ef401e86e1dcf6fdc9461e @x0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Tm_abs_d019b87433ef401e86e1dcf6fdc9461e))
  :named typing_Tm_abs_d019b87433ef401e86e1dcf6fdc9461e))
; typing_Tm_abs_e0b99b3218ce6656bff2748053ff688d
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(51,35-51,69); use=PulseCore.HoareStateMonad.fsti(51,35-51,69)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_e0b99b3218ce6656bff2748053ff688d @x0 @u1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e0b99b3218ce6656bff2748053ff688d @x0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_e0b99b3218ce6656bff2748053ff688d))
  :named typing_Tm_abs_e0b99b3218ce6656bff2748053ff688d))
; typing_Tm_abs_f75e24b73181c96923ef72d2b22f3912
;;; Fact-ids: Name PulseCore.HoareStateMonad.bind; Namespace PulseCore.HoareStateMonad
(assert
 (! ;; def=PulseCore.HoareStateMonad.fsti(52,40-52,94); use=PulseCore.HoareStateMonad.fsti(52,40-52,94)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (HasType
     (Tm_abs_f75e24b73181c96923ef72d2b22f3912 @x0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_f75e24b73181c96923ef72d2b22f3912 @x0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
    :qid typing_Tm_abs_f75e24b73181c96923ef72d2b22f3912))
  :named typing_Tm_abs_f75e24b73181c96923ef72d2b22f3912))
(push) ;; push{1
; universe local constant
(declare-fun s () Universe)
; universe local constant
(declare-fun a () Universe)
; universe local constant
(declare-fun b () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: a -> req_t s
(declare-fun Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 (Term Universe Term Universe) Term)
; kinding_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1)))
    :pattern
     ((HasType (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x0 @u1 @x2 @u3) (Tm_type (U_max @u3 @u1))))
    :qid kinding_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068))
  :named kinding_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@u5 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x2 @u3 @x4 @u5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x2 @u3 @x4 @u5)))
    :qid
     PulseCore.PartialNondeterministicHoareStateMonad_pre_typing_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068))
  :named
   PulseCore.PartialNondeterministicHoareStateMonad_pre_typing_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068))
; interpretation_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x1 @u2 @x3 @u4))
     (and
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 @x1)
         (HasType (ApplyTT @x0 @x5) (PulseCore.PartialNondeterministicHoareStateMonad.req_t @u2 @x3)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         PulseCore.PartialNondeterministicHoareStateMonad_interpretation_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x1 @u2 @x3 @u4)))
    :qid
     PulseCore.PartialNondeterministicHoareStateMonad_interpretation_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068))
  :named
   PulseCore.PartialNondeterministicHoareStateMonad_interpretation_Tm_arrow_966e7a3cdea4a9083a74fff1fb478068))
; _: a -> ens_t s b
(declare-fun
 Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
 (Term Universe Universe Term Term Universe)
 Term)
; kinding_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (HasType
     (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x0 @u1 @u2 @x3 @x4 @u5)
     (Tm_type (U_max (U_max @u5 @u1) @u2)))
    :pattern
     ((HasType
       (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x0 @u1 @u2 @x3 @x4 @u5)
       (Tm_type (U_max (U_max @u5 @u1) @u2))))
    :qid kinding_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94))
  :named kinding_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x2 @u3 @u4 @x5 @x6 @u7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x2 @u3 @u4 @x5 @x6 @u7)))
    :qid
     PulseCore.PartialNondeterministicHoareStateMonad_pre_typing_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94))
  :named
   PulseCore.PartialNondeterministicHoareStateMonad_pre_typing_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94))
; interpretation_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@u6 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x1 @u2 @u3 @x4 @x5 @u6))
     (and
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 @x1)
         (HasType
          (ApplyTT @x0 @x7)
          (PulseCore.PartialNondeterministicHoareStateMonad.ens_t @u2 @u3 @x4 @x5)))
        :pattern ((ApplyTT @x0 @x7))
        :qid
         PulseCore.PartialNondeterministicHoareStateMonad_interpretation_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x1 @u2 @u3 @x4 @x5 @u6)))
    :qid
     PulseCore.PartialNondeterministicHoareStateMonad_interpretation_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94))
  :named
   PulseCore.PartialNondeterministicHoareStateMonad_interpretation_Tm_arrow_188e938e0b17c6ab4b011bd2241afc94))


(declare-fun Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 (Term Term Term Term Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,13-42,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(42,4-42,14)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x3 @u1 @x4 @u0))
        (HasType @x7 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x3 @u1 @u2 @x4 @x5 @u0)))
       (HasType
        (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))
  :named non_total_function_typing_Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6))














(declare-fun
 Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-27,17); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
  :named refinement_kinding_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-27,17); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,13-61,21); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
      (Valid
       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,13-61,21); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
       (ApplyTT @x4 @x1))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,25-61,70); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType @x9 @x5)
          (HasType @x10 @x6)
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,39-61,52); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
          (Valid
           ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,39-61,52); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
           (ApplyTT (ApplyTT (ApplyTT @x7 @x1) @x9) @x10)))
         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,57-61,69); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
         (Valid
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,57-61,69); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
          (ApplyTT (ApplyTT @x8 @x9) @x10)))
        :qid refinement_interpretation_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
  :named refinement_interpretation_Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
; haseq for Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-27,17); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u1 @x4)))
    :pattern
     ((Valid
       (Prims.hasEq @u1 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
  :named haseqTm_refine_95e6e057f398b11b0fa0b01d8d0dcb06))
(declare-fun
 Tm_refine_978784b25078b83966c81af0eee38aef
 (Universe Universe Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_refine_978784b25078b83966c81af0eee38aef @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_978784b25078b83966c81af0eee38aef @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_978784b25078b83966c81af0eee38aef))
  :named refinement_kinding_Tm_refine_978784b25078b83966c81af0eee38aef))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_978784b25078b83966c81af0eee38aef @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple3
        @u2
        @u3
        U_zero
        @x12
        @x8
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,18-62,26); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
      (Valid
       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,18-62,26); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
       (ApplyTT @x5 @x6))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,30-62,95); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
      (exists ((@x13 Term) (@x14 Term))
       (! (and
         (HasType @x13 @x7)
         (HasType @x14 @x8)
         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,44-62,57); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
         (Valid
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,44-62,57); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
          (ApplyTT (ApplyTT (ApplyTT @x9 @x6) @x13) @x14))
         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,61-62,73); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
         (Valid
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,61-62,73); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
          (ApplyTT (ApplyTT @x10 @x13) @x14))
         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,77-62,94); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
         (Valid
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,77-62,94); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT @x11 @x13) @x14)
            (FStar.Pervasives.Native.__proj__Mktuple3__item___1
             @u2
             @u3
             U_zero
             @x12
             @x8
             PulseCore.PartialNondeterministicHoareStateMonad.ctr
             @x1))
           (FStar.Pervasives.Native.__proj__Mktuple3__item___2
            @u2
            @u3
            U_zero
            @x12
            @x8
            PulseCore.PartialNondeterministicHoareStateMonad.ctr
            @x1))))
        :qid refinement_interpretation_Tm_refine_978784b25078b83966c81af0eee38aef.1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_978784b25078b83966c81af0eee38aef @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid refinement_interpretation_Tm_refine_978784b25078b83966c81af0eee38aef))
  :named refinement_interpretation_Tm_refine_978784b25078b83966c81af0eee38aef))
; haseq for Tm_refine_978784b25078b83966c81af0eee38aef
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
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
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_978784b25078b83966c81af0eee38aef @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3
        @u0
        @u1
        U_zero
        @x10
        @x6
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_978784b25078b83966c81af0eee38aef @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))))
    :qid haseqTm_refine_978784b25078b83966c81af0eee38aef))
  :named haseqTm_refine_978784b25078b83966c81af0eee38aef))

(declare-fun Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple3
        @u2
        @u3
        U_zero
        @x6
        @x7
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
      (Valid
       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple3__item___1
          @u2
          @u3
          U_zero
          @x6
          @x7
          PulseCore.PartialNondeterministicHoareStateMonad.ctr
          @x1))
        (FStar.Pervasives.Native.__proj__Mktuple3__item___2
         @u2
         @u3
         U_zero
         @x6
         @x7
         PulseCore.PartialNondeterministicHoareStateMonad.ctr
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; haseq for Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3
        @u0
        @u1
        U_zero
        @x4
        @x5
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
(declare-fun
 Tm_refine_e86b961c65ab70222c6ae2eada6941e0
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_e86b961c65ab70222c6ae2eada6941e0 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_e86b961c65ab70222c6ae2eada6941e0 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_e86b961c65ab70222c6ae2eada6941e0))
  :named refinement_kinding_Tm_refine_e86b961c65ab70222c6ae2eada6941e0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e86b961c65ab70222c6ae2eada6941e0 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple3
        @u2
        @u3
        U_zero
        @x7
        @x8
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
      (Valid
       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT @x4 @x5) @x6)
         (FStar.Pervasives.Native.__proj__Mktuple3__item___1
          @u2
          @u3
          U_zero
          @x7
          @x8
          PulseCore.PartialNondeterministicHoareStateMonad.ctr
          @x1))
        (FStar.Pervasives.Native.__proj__Mktuple3__item___2
         @u2
         @u3
         U_zero
         @x7
         @x8
         PulseCore.PartialNondeterministicHoareStateMonad.ctr
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e86b961c65ab70222c6ae2eada6941e0 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_e86b961c65ab70222c6ae2eada6941e0))
  :named refinement_interpretation_Tm_refine_e86b961c65ab70222c6ae2eada6941e0))
; haseq for Tm_refine_e86b961c65ab70222c6ae2eada6941e0
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_e86b961c65ab70222c6ae2eada6941e0 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3
        @u0
        @u1
        U_zero
        @x5
        @x6
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_e86b961c65ab70222c6ae2eada6941e0 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_e86b961c65ab70222c6ae2eada6941e0))
  :named haseqTm_refine_e86b961c65ab70222c6ae2eada6941e0))















; Encoding query formula : forall (s: Type) (a: Type) (b: Type)
;   (req_f: PulseCore.PartialNondeterministicHoareStateMonad.req_t s)
;   (ens_f: PulseCore.PartialNondeterministicHoareStateMonad.ens_t s a)
;   (req_g: (_: a -> PulseCore.PartialNondeterministicHoareStateMonad.req_t s))
;   (ens_g: (_: a -> PulseCore.PartialNondeterministicHoareStateMonad.ens_t s b))
;   (f: PulseCore.PartialNondeterministicHoareStateMonad.pnst a req_f ens_f)
;   (g:
;   (x: a
;       -> FStar.Pervasives.Dv
;         (PulseCore.PartialNondeterministicHoareStateMonad.pnst b (req_g x) (ens_g x))))
;   (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p:
;     Prims.pure_post (PulseCore.PartialNondeterministicHoareStateMonad.pnst' b
;           (fun s0 -> req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1))
;           (fun s0 r s2 ->
;               req_f s0 /\ (exists (x: a) (s1: s). ens_f s0 x s1 /\ req_g x s1 /\ ens_g x s1 r s2))))
;   .
;     (forall (any_result:
;         PulseCore.PartialNondeterministicHoareStateMonad.pnst' b
;           (fun s0 -> req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1))
;           (fun s0 r s2 ->
;               req_f s0 /\ (exists (x: a) (s1: s). ens_f s0 x s1 /\ req_g x s1 /\ ens_g x s1 r s2))).
;         p any_result) ==>
;     (forall (s0: s{req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1)})
;         (t: PulseCore.PartialNondeterministicHoareStateMonad.tape)
;         (c: PulseCore.PartialNondeterministicHoareStateMonad.ctr).
;         (* - Could not prove post-condition *)
;         forall (p:
;           Prims.pure_post (res:
;               (b & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                 { req_f s0 /\
;                   (exists (x: a) (s1: s). ens_f s0 x s1 /\ req_g x s1 /\ ens_g x s1 res._1 res._2) }
;             )).
;           (forall (any_result:
;               res:
;               (b & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                 { req_f s0 /\
;                   (exists (x: a) (s1: s). ens_f s0 x s1 /\ req_g x s1 /\ ens_g x s1 res._1 res._2) })
;             .
;               p any_result) ==>
;           (forall (any_result: PulseCore.PartialNondeterministicHoareStateMonad.pnst' a req_f ens_f)
;             .
;               (req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1) ==> req_f s0) /\
;               (forall (any_result:
;                   s0: s{req_f s0 /\ (forall (x: a) (s1: s). ens_f s0 x s1 ==> req_g x s1)}).
;                   s0 == any_result ==>
;                   (forall (any_result:
;                       res:
;                       (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                         {ens_f s0 res._1 res._2})
;                       (b: a)
;                       (b: s)
;                       (b: PulseCore.PartialNondeterministicHoareStateMonad.ctr).
;                       any_result == (b, b, b) ==>
;                       (forall (any_result:
;                           PulseCore.PartialNondeterministicHoareStateMonad.pnst b
;                             (req_g b)
;                             (ens_g b))
;                           (any_result:
;                           PulseCore.PartialNondeterministicHoareStateMonad.pnst' b
;                             (req_g b)
;                             (ens_g b)).
;                           req_g b b /\
;                           (forall (any_result: s).
;                               b == any_result ==>
;                               (forall (any_result:
;                                   res:
;                                   (b & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                                     {ens_g b b res._1 res._2}).
;                                   ens_g b b any_result._1 any_result._2 ==>
;                                   req_f s0 /\
;                                   (exists (x: a) (s1: s).
;                                       ens_f s0 x s1 /\ req_g x s1 /\
;                                       ens_g x s1 any_result._1 any_result._2))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let bind’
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
   (forall
     ((@x0 Term)
      (@x1 Term)
      (@x2 Term)
      (@x3 Term)
      (@x4 Term)
      (@x5 Term)
      (@x6 Term)
      (@x7 Term)
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type s))
       (HasType @x1 (Tm_type a))
       (HasType @x2 (Tm_type b))
       (HasType @x3 (PulseCore.PartialNondeterministicHoareStateMonad.req_t s @x0))
       (HasType @x4 (PulseCore.PartialNondeterministicHoareStateMonad.ens_t s a @x0 @x1))
       (HasType @x5 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x1 s @x0 a))
       (HasType @x6 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x1 s b @x0 @x2 a))
       (HasType @x7 (PulseCore.PartialNondeterministicHoareStateMonad.pnst s a @x0 @x1 @x3 @x4))
       (HasType @x8 (Non_total_Tm_arrow_7aac0931ac08e504a9cdb249a2380aa6 @x1 @x0 @x2 @x5 @x6))
       (HasType @x9 Prims.unit))
      (forall ((@x10 Term))
       (! (implies
         (and
          (HasType
           @x10
           (Prims.pure_post
            s
            (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
             s
             b
             @x0
             @x2
             (Tm_abs_4e447a3eb508492f332d354bf7103dde @x0 s @x3 a @x1 @x4 @x5)
             (Tm_abs_28e0563f5e72fa0180100149994cf45a @x0 @x2 s b @x3 a @x1 @x4 @x5 @x6))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
          (forall ((@x11 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x11
               (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
                s
                b
                @x0
                @x2
                (Tm_abs_4e447a3eb508492f332d354bf7103dde @x0 s @x3 a @x1 @x4 @x5)
                (Tm_abs_28e0563f5e72fa0180100149994cf45a @x0 @x2 s b @x3 a @x1 @x4 @x5 @x6))))
             ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (ApplyTT @x10 @x11)))
            :pattern
             (;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=FStar.Pervasives.fsti(217,2-217,15)
               (ApplyTT @x10 @x11)))
            :qid @query.2)))
         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
         (forall ((@x11 Term) (@x12 Term) (@x13 Term))
          (! (implies
            (and
             (HasType @x11 (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 a s @x3 @x1 @x0 @x4 @x5))
             (HasType @x12 PulseCore.PartialNondeterministicHoareStateMonad.tape)
             (HasType @x13 PulseCore.PartialNondeterministicHoareStateMonad.ctr))
            ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
            (forall ((@x14 Term))
             (! (implies
               (and
                (HasType
                 @x14
                 (Prims.pure_post
                  (U_max b s)
                  (Tm_refine_978784b25078b83966c81af0eee38aef b s a @x3 @x11 @x1 @x0 @x4 @x5 @x6 @x2)))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                (forall ((@x15 Term))
                 (! (implies
                   (or
                    label_2
                    (HasType
                     @x15
                     (Tm_refine_978784b25078b83966c81af0eee38aef
                      b
                      s
                      a
                      @x3
                      @x11
                      @x1
                      @x0
                      @x4
                      @x5
                      @x6
                      @x2)))
                   ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                   (Valid
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                    (ApplyTT @x14 @x15)))
                  :pattern
                   (;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                     (ApplyTT @x14 @x15)))
                  :qid @query.5)))
               ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
               (forall ((@x15 Term))
                (! (implies
                  (HasType
                   @x15
                   (PulseCore.PartialNondeterministicHoareStateMonad.pnst_ s a @x0 @x1 @x3 @x4))
                  ;; def=Prims.fst(427,77-427,89); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                  (and
                   (implies
                    ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,13-61,70); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                    (and
                     ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,13-61,21); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                     (Valid
                      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,13-61,21); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                      (ApplyTT @x3 @x11))
                     ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,25-61,70); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                     (forall ((@x16 Term) (@x17 Term))
                      (! (implies
                        (and
                         (HasType @x16 @x1)
                         (HasType @x17 @x0)
                         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,39-61,52); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                         (Valid
                          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,39-61,52); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                          (ApplyTT (ApplyTT (ApplyTT @x4 @x11) @x16) @x17)))
                        ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,57-61,69); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                        (Valid
                         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(61,57-61,69); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                         (ApplyTT (ApplyTT @x5 @x16) @x17)))
                       :qid @query.7)))
                    ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                    (or
                     label_3
                     ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                     (Valid
                      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,22-44,24)
                      (ApplyTT @x3 @x11))))
                   ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                   (forall ((@x16 Term))
                    (! (implies
                      (and
                       (HasType
                        @x16
                        (Tm_refine_95e6e057f398b11b0fa0b01d8d0dcb06 a s @x3 @x1 @x0 @x4 @x5))
                       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-43,11); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                       (= @x11 @x16))
                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                      (forall ((@x17 Term))
                       (! (implies
                         (HasType
                          @x17
                          (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d a s @x4 @x11 @x1 @x0))
                         ;; def=Prims.fst(381,28-381,49); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                         (forall ((@x18 Term))
                          (! (implies
                            (HasType @x18 @x1)
                            ;; def=Prims.fst(381,28-381,49); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                            (forall ((@x19 Term))
                             (! (implies
                               (HasType @x19 @x0)
                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                               (forall ((@x20 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x20
                                    PulseCore.PartialNondeterministicHoareStateMonad.ctr)
                                   ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,6-44,14); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(44,6-44,14)
                                   (=
                                    @x17
                                    (FStar.Pervasives.Native.Mktuple3
                                     a
                                     s
                                     U_zero
                                     @x1
                                     @x0
                                     PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                     @x18
                                     @x19
                                     @x20)))
                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                                  (forall ((@x21 Term))
                                   (! (implies
                                     (HasType
                                      @x21
                                      (PulseCore.PartialNondeterministicHoareStateMonad.pnst
                                       s
                                       b
                                       @x0
                                       @x2
                                       (ApplyTT @x5 @x18)
                                       (ApplyTT @x6 @x18)))
                                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                                     (forall ((@x22 Term))
                                      (! (implies
                                        (HasType
                                         @x22
                                         (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
                                          s
                                          b
                                          @x0
                                          @x2
                                          (ApplyTT @x5 @x18)
                                          (ApplyTT @x6 @x18)))
                                        ;; def=Prims.fst(427,77-427,89); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                                        (and
                                         ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,9-45,11)
                                         (or
                                          label_4
                                          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,9-45,11)
                                          (Valid
                                           ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,9-45,11)
                                           (ApplyTT (ApplyTT @x5 @x18) @x19)))
                                         ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                                         (forall ((@x23 Term))
                                          (! (implies
                                            (and
                                             (HasType @x23 @x0)
                                             ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-44,11); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                                             (= @x19 @x23))
                                            ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(43,18-45,15)
                                            (forall ((@x24 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x24
                                                 (Tm_refine_e86b961c65ab70222c6ae2eada6941e0
                                                  b
                                                  s
                                                  @x6
                                                  @x18
                                                  @x19
                                                  @x2
                                                  @x0))
                                                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                (Valid
                                                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT (ApplyTT @x6 @x18) @x19)
                                                   (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                                    b
                                                    s
                                                    U_zero
                                                    @x2
                                                    @x0
                                                    PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                                    @x24))
                                                  (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                                   b
                                                   s
                                                   U_zero
                                                   @x2
                                                   @x0
                                                   PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                                   @x24))))
                                               ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,18-62,95); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                               (and
                                                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,18-62,26); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                (or
                                                 label_5
                                                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,18-62,26); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                 (Valid
                                                  ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,18-62,26); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                  (ApplyTT @x3 @x11)))
                                                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,30-62,95); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                (or
                                                 label_6
                                                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,30-62,95); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                 (exists ((@x25 Term) (@x26 Term))
                                                  (! (and
                                                    (HasType @x25 @x1)
                                                    (HasType @x26 @x0)
                                                    ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,44-62,57); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                    (Valid
                                                     ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,44-62,57); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                     (ApplyTT (ApplyTT (ApplyTT @x4 @x11) @x25) @x26))
                                                    ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,61-62,73); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                    (Valid
                                                     ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,61-62,73); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                     (ApplyTT (ApplyTT @x5 @x25) @x26))
                                                    ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,77-62,94); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                    (Valid
                                                     ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(62,77-62,94); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(45,2-45,15)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT (ApplyTT @x6 @x25) @x26)
                                                       (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                                        b
                                                        s
                                                        U_zero
                                                        @x2
                                                        @x0
                                                        PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                                        @x24))
                                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                                       b
                                                       s
                                                       U_zero
                                                       @x2
                                                       @x0
                                                       PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                                       @x24))))
                                                   :qid @query.17)))))
                                              :qid @query.16)))
                                           :qid @query.15))))
                                       :qid @query.14)))
                                    :qid @query.13)))
                                 :qid @query.12)))
                              :qid @query.11)))
                           :qid @query.10)))
                        :qid @query.9)))
                     :qid @query.8))))
                 :qid @query.6)))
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

; QUERY ID: (PulseCore.PartialNondeterministicHoareStateMonad.bind, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Non_total_Tm_arrow_178d769b0b21017f9d3788f1895b473f (Term Term Term Term Term) Term)
; _: a -> ens_t s b
(declare-fun
 Tm_arrow_188e938e0b17c6ab4b011bd2241afc94
 (Term Universe Universe Term Term Universe)
 Term)
; _: a -> req_t s
(declare-fun Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 (Term Universe Term Universe) Term)
; Typing for non-total arrows
;;; Fact-ids: Name PulseCore.PartialNondeterministicHoareStateMonad.bind; Namespace PulseCore.PartialNondeterministicHoareStateMonad
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,13)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(52,8-59,48); use=PulseCore.PartialNondeterministicHoareStateMonad.fsti(59,12-59,13)
    (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (HasType @x6 (Tm_arrow_966e7a3cdea4a9083a74fff1fb478068 @x3 @u1 @x4 @u0))
        (HasType @x7 (Tm_arrow_188e938e0b17c6ab4b011bd2241afc94 @x3 @u1 @u2 @x4 @x5 @u0)))
       (HasType
        (Non_total_Tm_arrow_178d769b0b21017f9d3788f1895b473f @x3 @x4 @x5 @x6 @x7)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_178d769b0b21017f9d3788f1895b473f @x3 @x4 @x5 @x6 @x7)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_178d769b0b21017f9d3788f1895b473f.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_178d769b0b21017f9d3788f1895b473f))
  :named non_total_function_typing_Non_total_Tm_arrow_178d769b0b21017f9d3788f1895b473f))
(push) ;; push{1
; universe local constant
(declare-fun s () Universe)
; universe local constant
(declare-fun a () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_type (U_max (U_max @u0 U_zero) @u1)))
    :pattern
     ((HasType
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 U_zero) @u1))))
    :qid refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_kinding_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple3
        @u2
        @u3
        U_zero
        @x6
        @x7
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))
      ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
      (Valid
       ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
       (ApplyTT
        (ApplyTT
         (ApplyTT @x4 @x5)
         (FStar.Pervasives.Native.__proj__Mktuple3__item___1
          @u2
          @u3
          U_zero
          @x6
          @x7
          PulseCore.PartialNondeterministicHoareStateMonad.ctr
          @x1))
        (FStar.Pervasives.Native.__proj__Mktuple3__item___2
         @u2
         @u3
         U_zero
         @x6
         @x7
         PulseCore.PartialNondeterministicHoareStateMonad.ctr
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named refinement_interpretation_Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
; haseq for Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(30,5-32,4); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid
      (Prims.hasEq
       (U_max (U_max @u0 U_zero) @u1)
       (FStar.Pervasives.Native.tuple3
        @u0
        @u1
        U_zero
        @x4
        @x5
        PulseCore.PartialNondeterministicHoareStateMonad.ctr))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max (U_max @u0 U_zero) @u1)
        (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))
  :named haseqTm_refine_98e404062d68ba8f8bf09fab4ed7ef1d))



; Imprecise function encoding
(declare-fun
 Tm_abs_PulseCore.PartialNondeterministicHoareStateMonad_307
 (Term Term Term Term Term Term Term)
 Term)
; Encoding query formula : forall (s: Type)
;   (a: Type)
;   (req_f: PulseCore.PartialNondeterministicHoareStateMonad.req_t s)
;   (ens_f: PulseCore.PartialNondeterministicHoareStateMonad.ens_t s a)
;   (req_g: PulseCore.PartialNondeterministicHoareStateMonad.req_t s)
;   (ens_g: PulseCore.PartialNondeterministicHoareStateMonad.ens_t s a)
;   (f: PulseCore.PartialNondeterministicHoareStateMonad.pnst a req_f ens_f).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post (PulseCore.PartialNondeterministicHoareStateMonad.pnst a req_g ens_g)).
;     (forall (s: s). req_g s ==> req_f s) /\
;     (forall (s0: s) (x: a) (s1: s). req_g s0 /\ ens_f s0 x s1 ==> ens_g s0 x s1) /\
;     (forall (pure_result: PulseCore.PartialNondeterministicHoareStateMonad.pnst a req_g ens_g).
;         p pure_result) ==>
;     (forall (_: Prims.unit).
;         (* - Could not prove post-condition *)
;         forall (p:
;           Prims.pure_post (PulseCore.PartialNondeterministicHoareStateMonad.pnst' a req_g ens_g)).
;           (forall (any_result: PulseCore.PartialNondeterministicHoareStateMonad.pnst' a req_g ens_g)
;             .
;               p any_result) ==>
;           (forall (s0: s{req_g s0})
;               (t: PulseCore.PartialNondeterministicHoareStateMonad.tape)
;               (c: PulseCore.PartialNondeterministicHoareStateMonad.ctr).
;               (* - Could not prove post-condition *)
;               forall (p:
;                 Prims.pure_post (res:
;                     (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                       {ens_g s0 res._1 res._2})).
;                 (forall (any_result:
;                     res:
;                     (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                       {ens_g s0 res._1 res._2}).
;                     p any_result) ==>
;                 (forall (any_result:
;                     PulseCore.PartialNondeterministicHoareStateMonad.pnst' a req_f ens_f).
;                     (req_g s0 ==> req_f s0) /\
;                     (forall (any_result: s0: s{req_g s0}).
;                         s0 == any_result ==>
;                         (forall (any_result:
;                             res:
;                             (a & s & PulseCore.PartialNondeterministicHoareStateMonad.ctr)
;                               {ens_f s0 res._1 res._2}).
;                             ens_f s0 any_result._1 any_result._2 ==>
;                             ens_g s0 any_result._1 any_result._2))))) /\
;     (forall (any_result: PulseCore.PartialNondeterministicHoareStateMonad.pnst a req_g ens_g).
;         any_result ==
;         (fun _ ->
;             fun s0 t c ->
;               let _ = f () in
;               _ s0 t c) ==>
;         (forall (return_val: PulseCore.PartialNondeterministicHoareStateMonad.pnst a req_g ens_g).
;             return_val == any_result ==> p return_val))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let weaken’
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
       (HasType @x0 (Tm_type s))
       (HasType @x1 (Tm_type a))
       (HasType @x2 (PulseCore.PartialNondeterministicHoareStateMonad.req_t s @x0))
       (HasType @x3 (PulseCore.PartialNondeterministicHoareStateMonad.ens_t s a @x0 @x1))
       (HasType @x4 (PulseCore.PartialNondeterministicHoareStateMonad.req_t s @x0))
       (HasType @x5 (PulseCore.PartialNondeterministicHoareStateMonad.ens_t s a @x0 @x1))
       (HasType @x6 (PulseCore.PartialNondeterministicHoareStateMonad.pnst s a @x0 @x1 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x7 Term))
       (! (implies
         (and
          (HasType
           @x7
           (Prims.pure_post
            U_zero
            (PulseCore.PartialNondeterministicHoareStateMonad.pnst s a @x0 @x1 @x4 @x5)))
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(74,8-74,39); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 @x0)
              ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(74,19-74,26); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (Valid
               ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(74,19-74,26); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
               (ApplyTT @x4 @x8)))
             ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(74,31-74,38); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
             (Valid
              ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(74,31-74,38); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (ApplyTT @x2 @x8)))
            :qid @query.2))
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(75,8-75,71); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
          (forall ((@x8 Term) (@x9 Term) (@x10 Term))
           (! (implies
             (and
              (HasType @x8 @x0)
              (HasType @x9 @x1)
              (HasType @x10 @x0)
              ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(75,26-75,34); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (Valid
               ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(75,26-75,34); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
               (ApplyTT @x4 @x8))
              ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(75,38-75,51); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (Valid
               ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(75,38-75,51); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
               (ApplyTT (ApplyTT (ApplyTT @x3 @x8) @x9) @x10)))
             ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(75,57-75,70); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
             (Valid
              ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fsti(75,57-75,70); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (ApplyTT (ApplyTT (ApplyTT @x5 @x8) @x9) @x10)))
            :qid @query.3))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
          (forall ((@x8 Term))
           (! (implies
             (or
              label_1
              (HasType
               @x8
               (PulseCore.PartialNondeterministicHoareStateMonad.pnst s a @x0 @x1 @x4 @x5)))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (ApplyTT @x7 @x8)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
               (ApplyTT @x7 @x8)))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
         (and
          ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
          (forall ((@x8 Term))
           (! (implies
             (HasType @x8 Prims.unit)
             ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType
                  @x9
                  (Prims.pure_post
                   s
                   (PulseCore.PartialNondeterministicHoareStateMonad.pnst_ s a @x0 @x1 @x4 @x5)))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                 (forall ((@x10 Term))
                  (! (implies
                    (or
                     label_2
                     (HasType
                      @x10
                      (PulseCore.PartialNondeterministicHoareStateMonad.pnst_ s a @x0 @x1 @x4 @x5)))
                    ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                    (Valid
                     ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                     (ApplyTT @x9 @x10)))
                   :pattern
                    (;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                      (ApplyTT @x9 @x10)))
                   :qid @query.7)))
                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                 (! (implies
                   (and
                    (HasType @x10 (Tm_refine_1817f777d5994383ef13cd5575240364 s @x4 @x0))
                    (HasType @x11 PulseCore.PartialNondeterministicHoareStateMonad.tape)
                    (HasType @x12 PulseCore.PartialNondeterministicHoareStateMonad.ctr))
                   ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                   (forall ((@x13 Term))
                    (! (implies
                      (and
                       (HasType
                        @x13
                        (Prims.pure_post
                         (U_max a s)
                         (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d a s @x5 @x10 @x1 @x0)))
                       ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                       (forall ((@x14 Term))
                        (! (implies
                          (or
                           label_3
                           (HasType
                            @x14
                            (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d a s @x5 @x10 @x1 @x0)))
                          ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                          (Valid
                           ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                           (ApplyTT @x13 @x14)))
                         :pattern
                          (;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                           (Valid
                            ;; def=Prims.fst(419,90-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                            (ApplyTT @x13 @x14)))
                         :qid @query.10)))
                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                      (forall ((@x14 Term))
                       (! (implies
                         (HasType
                          @x14
                          (PulseCore.PartialNondeterministicHoareStateMonad.pnst_
                           s
                           a
                           @x0
                           @x1
                           @x2
                           @x3))
                         ;; def=Prims.fst(427,77-427,89); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                         (and
                          (implies
                           ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,24-48,26)
                           (Valid
                            ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,24-48,26)
                            (ApplyTT @x4 @x10))
                           ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,24-48,26)
                           (or
                            label_4
                            ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,24-48,26)
                            (Valid
                             ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,9-27,15); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,24-48,26)
                             (ApplyTT @x2 @x10))))
                          ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                          (forall ((@x15 Term))
                           (! (implies
                             (and
                              (HasType @x15 (Tm_refine_1817f777d5994383ef13cd5575240364 s @x4 @x0))
                              ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(27,2-48,11); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                              (= @x10 @x15))
                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                             (forall ((@x16 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x16
                                  (Tm_refine_98e404062d68ba8f8bf09fab4ed7ef1d a s @x3 @x10 @x1 @x0))
                                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                                 (Valid
                                  ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT @x3 @x10)
                                    (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                     a
                                     s
                                     U_zero
                                     @x1
                                     @x0
                                     PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                     @x16))
                                   (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                    a
                                    s
                                    U_zero
                                    @x1
                                    @x0
                                    PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                    @x16))))
                                ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                                (or
                                 label_5
                                 ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                                 (Valid
                                  ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(31,4-31,25); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT @x5 @x10)
                                    (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                     a
                                     s
                                     U_zero
                                     @x1
                                     @x0
                                     PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                     @x16))
                                   (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                    a
                                    s
                                    U_zero
                                    @x1
                                    @x0
                                    PulseCore.PartialNondeterministicHoareStateMonad.ctr
                                    @x16)))))
                               :qid @query.13)))
                            :qid @query.12))))
                        :qid @query.11)))
                     :qid @query.9)))
                  :qid @query.8)))
               :qid @query.6)))
            :qid @query.5))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType
               @x8
               (PulseCore.PartialNondeterministicHoareStateMonad.pnst s a @x0 @x1 @x4 @x5))
              ;; def=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30); use=PulseCore.PartialNondeterministicHoareStateMonad.fst(48,19-48,30)
              (=
               @x8
               (Tm_abs_PulseCore.PartialNondeterministicHoareStateMonad_307
                @x0
                @x4
                @x1
                @x3
                @x2
                @x6
                @x5)))
             ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType
                  @x9
                  (PulseCore.PartialNondeterministicHoareStateMonad.pnst s a @x0 @x1 @x4 @x5))
                 ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                 (= @x9 @x8))
                ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                (Valid
                 ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                 (ApplyTT @x7 @x9)))
               :qid @query.15)))
            :qid @query.14))))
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

; QUERY ID: (PulseCore.PartialNondeterministicHoareStateMonad.weaken, 1)
; STATUS: unsat
