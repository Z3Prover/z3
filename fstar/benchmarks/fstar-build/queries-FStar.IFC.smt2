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

(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
; Constructor
(declare-fun FStar.IFC.SemiLattice (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.IFC.SemiLattice_@0 (Term) Universe)
; Projector
(declare-fun FStar.IFC.SemiLattice_@carrier (Term) Term)
; Projector
(declare-fun FStar.IFC.SemiLattice_@lub (Term) Term)
; Projector
(declare-fun FStar.IFC.SemiLattice_@top (Term) Term)
(declare-fun FStar.IFC.__proj__SemiLattice__item__carrier (Universe Term) Term)
(declare-fun FStar.IFC.associative (Universe Term Term) Term)
(declare-fun FStar.IFC.commutative (Universe Term Term) Term)
(declare-fun FStar.IFC.hide (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.IFC.idempotent (Universe Term Term) Term)
(declare-fun FStar.IFC.lattice_element (Universe Term) Term)
(declare-fun FStar.IFC.protected (Universe Universe Term Term Term) Term)
(declare-fun FStar.IFC.reveal (Universe Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.IFC.semilattice (Universe) Term)
(declare-fun FStar.IFC.sl (Universe) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_05431aabec0e0df0542bb859ffa7b48e (Term Universe Term Term) Term)
(declare-fun Tm_abs_6f638d66e8e936f7df8061da26416397 (Term Universe Term) Term)
(declare-fun Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 (Term Universe Term Term) Term)
(declare-fun Tm_abs_aae8e44e94204ab25237f29d76e45f99 (Term Universe Term) Term)
(declare-fun Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_da729e4fae31bc411d2d9a03e4540e23 (Term Universe Term) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0b3002bc3dc72f8010903870137438f8 (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; Discriminator definition
(define-fun is-FStar.IFC.SemiLattice ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 149)
  (=
   __@x0
   (FStar.IFC.SemiLattice
    (FStar.IFC.SemiLattice_@0 __@x0)
    (FStar.IFC.SemiLattice_@carrier __@x0)
    (FStar.IFC.SemiLattice_@top __@x0)
    (FStar.IFC.SemiLattice_@lub __@x0)))))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 149 (Term_constr_id (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)))
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.IFC.SemiLattice))
  :named constructor_distinct_FStar.IFC.SemiLattice))
; Constructor distinct
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-54,16); use=FStar.IFC.fsti(54,5-54,16)
  (forall ((@u0 Universe))
   (! (= 140 (Term_constr_id (FStar.IFC.semilattice @u0)))
    :pattern ((FStar.IFC.semilattice @u0))
    :qid constructor_distinct_FStar.IFC.semilattice))
  :named constructor_distinct_FStar.IFC.semilattice))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1))
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u1 @x2))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :qid data_elim_FStar.IFC.SemiLattice))
  :named data_elim_FStar.IFC.SemiLattice))
; data constructor typing intro
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u1 @x2)))
     (HasTypeFuel @u0 (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :pattern ((HasTypeFuel @u0 (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :qid data_typing_intro_FStar.IFC.SemiLattice@tok))
  :named data_typing_intro_FStar.IFC.SemiLattice@tok))
; Equation for FStar.IFC.associative
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,4-40,15); use=FStar.IFC.fsti(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IFC.associative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2)))
    :pattern ((FStar.IFC.associative @u0 @x1 @x2))
    :qid defn_equation_FStar.IFC.associative))
  :named defn_equation_FStar.IFC.associative))
; Equation for FStar.IFC.commutative
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,4-43,15); use=FStar.IFC.fsti(43,4-43,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IFC.commutative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
    :pattern ((FStar.IFC.commutative @u0 @x1 @x2))
    :qid defn_equation_FStar.IFC.commutative))
  :named defn_equation_FStar.IFC.commutative))
; Equation for FStar.IFC.idempotent
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,4-46,14); use=FStar.IFC.fsti(46,4-46,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IFC.idempotent @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u0 @x2)))
    :pattern ((FStar.IFC.idempotent @u0 @x1 @x2))
    :qid defn_equation_FStar.IFC.idempotent))
  :named defn_equation_FStar.IFC.idempotent))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.IFC.associative
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,4-40,15); use=FStar.IFC.fsti(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.IFC.associative @u0 @x1 @x2))
     ;; def=FStar.IFC.fsti(40,40-40,80); use=FStar.IFC.fsti(40,40-40,80)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=FStar.IFC.fsti(40,54-40,80); use=FStar.IFC.fsti(40,54-40,80)
        (=
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
       :qid equation_FStar.IFC.associative.1)))
    :pattern ((FStar.IFC.associative @u0 @x1 @x2))
    :qid equation_FStar.IFC.associative))
  :named equation_FStar.IFC.associative))
; Equation for FStar.IFC.commutative
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,4-43,15); use=FStar.IFC.fsti(43,4-43,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.IFC.commutative @u0 @x1 @x2))
     ;; def=FStar.IFC.fsti(43,40-43,66); use=FStar.IFC.fsti(43,40-43,66)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.IFC.fsti(43,52-43,66); use=FStar.IFC.fsti(43,52-43,66)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid equation_FStar.IFC.commutative.1)))
    :pattern ((FStar.IFC.commutative @u0 @x1 @x2))
    :qid equation_FStar.IFC.commutative))
  :named equation_FStar.IFC.commutative))
; Equation for FStar.IFC.hide
;;; Fact-ids: Name FStar.IFC.hide; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fst(21,4-21,8); use=FStar.IFC.fst(21,4-21,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5) @x5)
    :pattern ((FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.IFC.hide))
  :named equation_FStar.IFC.hide))
; Equation for FStar.IFC.idempotent
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,4-46,14); use=FStar.IFC.fsti(46,4-46,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.IFC.idempotent @u0 @x1 @x2))
     ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.IFC.fsti(46,49-46,59); use=FStar.IFC.fsti(46,49-46,59)
        (= (ApplyTT (ApplyTT @x2 @x3) @x3) @x3))
       :qid equation_FStar.IFC.idempotent.1)))
    :pattern ((FStar.IFC.idempotent @u0 @x1 @x2))
    :qid equation_FStar.IFC.idempotent))
  :named equation_FStar.IFC.idempotent))
; Equation for FStar.IFC.lattice_element
;;; Fact-ids: Name FStar.IFC.lattice_element; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(66,4-66,19); use=FStar.IFC.fsti(66,4-66,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.lattice_element @u0 @x1)
     (FStar.Ghost.erased
      @u0
      (FStar.IFC.__proj__SemiLattice__item__carrier
       @u0
       (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))))
    :pattern ((FStar.IFC.lattice_element @u0 @x1))
    :qid equation_FStar.IFC.lattice_element))
  :named equation_FStar.IFC.lattice_element))
; Equation for FStar.IFC.protected
;;; Fact-ids: Name FStar.IFC.protected; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fst(18,4-18,13); use=FStar.IFC.fst(18,4-18,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4) @x4)
    :pattern ((FStar.IFC.protected @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.IFC.protected))
  :named equation_FStar.IFC.protected))
; Equation for FStar.IFC.reveal
;;; Fact-ids: Name FStar.IFC.reveal; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fst(20,4-20,10); use=FStar.IFC.fst(20,4-20,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5) @x5)
    :pattern ((FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.IFC.reveal))
  :named equation_FStar.IFC.reveal))
; Equation for FStar.IFC.sl
;;; Fact-ids: Name FStar.IFC.sl; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(63,4-63,6); use=FStar.IFC.fsti(63,4-63,6)
  (forall ((@u0 Universe))
   (! (= (FStar.IFC.sl @u0) (FStar.Ghost.erased (U_succ @u0) (FStar.IFC.semilattice @u0)))
    :pattern ((FStar.IFC.sl @u0))
    :qid equation_FStar.IFC.sl))
  :named equation_FStar.IFC.sl))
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
; inversion axiom
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-54,16); use=FStar.IFC.fsti(54,5-54,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.IFC.semilattice @u2))
     (and (is-FStar.IFC.SemiLattice @x1) (= @u2 (FStar.IFC.SemiLattice_@0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.IFC.semilattice @u2)))
    :qid fuel_guarded_inversion_FStar.IFC.semilattice))
  :named fuel_guarded_inversion_FStar.IFC.semilattice))
; function token typing
;;; Fact-ids: Name FStar.IFC.sl; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(63,4-63,6); use=FStar.IFC.fsti(63,4-63,6)
  (forall ((@u0 Universe))
   (! (HasType (FStar.IFC.sl @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.IFC.sl @u0))
    :qid function_token_typing_FStar.IFC.sl))
  :named function_token_typing_FStar.IFC.sl))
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
; haseq for Tm_refine_0b3002bc3dc72f8010903870137438f8
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1))))
    :qid haseqTm_refine_0b3002bc3dc72f8010903870137438f8))
  :named haseqTm_refine_0b3002bc3dc72f8010903870137438f8))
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
; interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x4) @x0) (ApplyTT (ApplyTT @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
; interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
  :named interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
; interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,49-40,80); use=FStar.IFC.fsti(40,49-40,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
  :named interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
; interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      @x1
      (ApplyTT (ApplyTT @x3 (ApplyTT (ApplyTT @x3 @x4) @x5)) @x0)
      (ApplyTT (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x3 @x5) @x0))))
    :pattern ((ApplyTT (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
  :named interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
; interpretation_Tm_abs_da729e4fae31bc411d2d9a03e4540e23
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u2 @x3) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x0) @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
  :named interpretation_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-54,16); use=FStar.IFC.fsti(54,5-54,16)
  (forall ((@u0 Universe))
   (! (HasType (FStar.IFC.semilattice @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.IFC.semilattice @u0))
    :qid kinding_FStar.IFC.semilattice@tok))
  :named kinding_FStar.IFC.semilattice@tok))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,40-40,80); use=FStar.IFC.fsti(40,40-40,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2)))
     ;; def=FStar.IFC.fsti(40,40-40,80); use=FStar.IFC.fsti(40,40-40,80)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=FStar.IFC.fsti(40,54-40,80); use=FStar.IFC.fsti(40,54-40,80)
        (=
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
       :qid l_quant_interp_a63d6ce84371dae30eee063f4c362968.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2))))
    :qid l_quant_interp_a63d6ce84371dae30eee063f4c362968))
  :named l_quant_interp_a63d6ce84371dae30eee063f4c362968))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u0 @x2)))
     ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.IFC.fsti(46,49-46,59); use=FStar.IFC.fsti(46,49-46,59)
        (= (ApplyTT (ApplyTT @x2 @x3) @x3) @x3))
       :qid l_quant_interp_b33bdd09fa8d8ae128057ef474dbb0df.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u0 @x2))))
    :qid l_quant_interp_b33bdd09fa8d8ae128057ef474dbb0df))
  :named l_quant_interp_b33bdd09fa8d8ae128057ef474dbb0df))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,40-43,66); use=FStar.IFC.fsti(43,40-43,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
     ;; def=FStar.IFC.fsti(43,40-43,66); use=FStar.IFC.fsti(43,40-43,66)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.IFC.fsti(43,52-43,66); use=FStar.IFC.fsti(43,52-43,66)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2))))
    :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
  :named l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
; Lemma: FStar.Ghost.hide_reveal
;;; Fact-ids: Name FStar.Ghost.hide_reveal; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     ;; def=FStar.Ghost.fsti(58,21-58,43); use=FStar.Ghost.fsti(58,21-58,43)
     (= (FStar.Ghost.hide @u0 @x1 (FStar.Ghost.reveal @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.hide_reveal))
  :named lemma_FStar.Ghost.hide_reveal))
; Lemma: FStar.Ghost.reveal_hide
;;; Fact-ids: Name FStar.Ghost.reveal_hide; Namespace FStar.Ghost
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     ;; def=FStar.Ghost.fsti(60,51-60,73); use=FStar.Ghost.fsti(60,51-60,73)
     (= (FStar.Ghost.reveal @u0 @x1 (FStar.Ghost.hide @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid lemma_FStar.Ghost.reveal_hide))
  :named lemma_FStar.Ghost.reveal_hide))
; Projector equation
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__carrier; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(56,7-56,14); use=FStar.IFC.fsti(56,7-56,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1) (FStar.IFC.SemiLattice_@carrier @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1))
    :qid proj_equation_FStar.IFC.SemiLattice_@carrier))
  :named proj_equation_FStar.IFC.SemiLattice_@carrier))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@0 (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@0))
  :named projection_inverse_FStar.IFC.SemiLattice_@0))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@carrier (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@carrier))
  :named projection_inverse_FStar.IFC.SemiLattice_@carrier))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@lub (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@lub))
  :named projection_inverse_FStar.IFC.SemiLattice_@lub))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@top (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@top))
  :named projection_inverse_FStar.IFC.SemiLattice_@top))
; refinement_interpretation
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x3 @u2))
      ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
      (Valid
       ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
       (FStar.IFC.associative @u2 @x3 @x1))
      ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
      (Valid
       ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
       (FStar.IFC.commutative @u2 @x3 @x1))
      ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
      (Valid
       ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
       (FStar.IFC.idempotent @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0b3002bc3dc72f8010903870137438f8))
  :named refinement_interpretation_Tm_refine_0b3002bc3dc72f8010903870137438f8))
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
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0b3002bc3dc72f8010903870137438f8))
  :named refinement_kinding_Tm_refine_0b3002bc3dc72f8010903870137438f8))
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
; subterm ordering
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :qid subterm_ordering_FStar.IFC.SemiLattice))
  :named subterm_ordering_FStar.IFC.SemiLattice))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Ghost.erased @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid typing_FStar.Ghost.erased))
  :named typing_FStar.Ghost.erased))
; free var typing
;;; Fact-ids: Name FStar.Ghost.hide; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(55,4-55,8); use=FStar.Ghost.fsti(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Ghost.hide @u0 @x1 @x2) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.hide @u0 @x1 @x2))
    :qid typing_FStar.Ghost.hide))
  :named typing_FStar.Ghost.hide))
; free var typing
;;; Fact-ids: Name FStar.Ghost.reveal; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(53,4-53,10); use=FStar.Ghost.fsti(53,4-53,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Ghost.erased @u0 @x1)))
     (HasType (FStar.Ghost.reveal @u0 @x1 @x2) @x1))
    :pattern ((FStar.Ghost.reveal @u0 @x1 @x2))
    :qid typing_FStar.Ghost.reveal))
  :named typing_FStar.Ghost.reveal))
; free var typing
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__carrier; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(56,7-56,14); use=FStar.IFC.fsti(56,7-56,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.IFC.semilattice @u0))
     (HasType (FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1))
    :qid typing_FStar.IFC.__proj__SemiLattice__item__carrier))
  :named typing_FStar.IFC.__proj__SemiLattice__item__carrier))
; free var typing
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,4-40,15); use=FStar.IFC.fsti(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.IFC.associative @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.IFC.associative @u0 @x1 @x2))
    :qid typing_FStar.IFC.associative))
  :named typing_FStar.IFC.associative))
; free var typing
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,4-43,15); use=FStar.IFC.fsti(43,4-43,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.IFC.commutative @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.IFC.commutative @u0 @x1 @x2))
    :qid typing_FStar.IFC.commutative))
  :named typing_FStar.IFC.commutative))
; free var typing
;;; Fact-ids: Name FStar.IFC.hide; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fst(21,4-21,8); use=FStar.IFC.fst(21,4-21,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 @x4))
     (HasType (FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5) (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.IFC.hide))
  :named typing_FStar.IFC.hide))
; free var typing
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,4-46,14); use=FStar.IFC.fsti(46,4-46,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.IFC.idempotent @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.IFC.idempotent @u0 @x1 @x2))
    :qid typing_FStar.IFC.idempotent))
  :named typing_FStar.IFC.idempotent))
; free var typing
;;; Fact-ids: Name FStar.IFC.lattice_element; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(66,4-66,19); use=FStar.IFC.fsti(66,4-66,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.IFC.sl @u0))
     (HasType (FStar.IFC.lattice_element @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.IFC.lattice_element @u0 @x1))
    :qid typing_FStar.IFC.lattice_element))
  :named typing_FStar.IFC.lattice_element))
; free var typing
;;; Fact-ids: Name FStar.IFC.protected; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fst(18,4-18,13); use=FStar.IFC.fst(18,4-18,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1)))
     (HasType (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :pattern ((FStar.IFC.protected @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.IFC.protected))
  :named typing_FStar.IFC.protected))
; free var typing
;;; Fact-ids: Name FStar.IFC.reveal; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fst(20,4-20,10); use=FStar.IFC.fst(20,4-20,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4)))
     (HasType (FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5) @x4))
    :pattern ((FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.IFC.reveal))
  :named typing_FStar.IFC.reveal))
; free var typing
;;; Fact-ids: Name FStar.IFC.sl; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(63,4-63,6); use=FStar.IFC.fsti(63,4-63,6)
  (forall ((@u0 Universe))
   (! (HasType (FStar.IFC.sl @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.IFC.sl @u0))
    :qid typing_FStar.IFC.sl))
  :named typing_FStar.IFC.sl))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
; typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; typing_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2))
    :qid typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
; typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
  :named typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
; typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,49-40,80); use=FStar.IFC.fsti(40,49-40,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x0 @u1 @x2))
    :qid typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
  :named typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
; typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
  :named typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
; typing_Tm_abs_da729e4fae31bc411d2d9a03e4540e23
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x0 @u1 @x2))
    :qid typing_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
  :named typing_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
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
(declare-fun uu___76 () Universe)
; universe local constant
(declare-fun uu___77 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (l: FStar.IFC.sl) (t: FStar.IFC.lattice_element l) (b: Type) (x: b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.IFC.reveal (FStar.IFC.hide x) == x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_hide’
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
       (HasType @x0 (FStar.IFC.sl uu___76))
       (HasType @x1 (FStar.IFC.lattice_element uu___76 @x0))
       (HasType @x2 (Tm_type uu___77))
       (HasType @x3 @x2))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.IFC.fst(22,29-22,31)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.IFC.fsti(90,45-90,73); use=FStar.IFC.fst(22,29-22,31)
              (or
               label_2
               ;; def=FStar.IFC.fsti(90,45-90,73); use=FStar.IFC.fst(22,29-22,31)
               (=
                (FStar.IFC.reveal
                 uu___76
                 uu___77
                 @x0
                 @x1
                 @x2
                 (FStar.IFC.hide uu___76 uu___77 @x0 @x1 @x2 @x3))
                @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(22,29-22,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(22,29-22,31)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(22,29-22,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(22,29-22,31)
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

; QUERY ID: (FStar.IFC.reveal_hide, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.IFC.reveal_hide
;;; Fact-ids: Name FStar.IFC.reveal_hide; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 @x4))
     ;; def=FStar.IFC.fsti(90,45-90,73); use=FStar.IFC.fst(22,4-22,15)
     (= (FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 (FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5)) @x5))
    :pattern ((FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.IFC.reveal_hide))
  :named lemma_FStar.IFC.reveal_hide))
(push) ;; push{1
; universe local constant
(declare-fun uu___82 () Universe)
; universe local constant
(declare-fun uu___83 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (sl: FStar.IFC.sl) (l: FStar.IFC.lattice_element sl) (b: Type) (x: FStar.IFC.protected l b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). FStar.IFC.hide (FStar.IFC.reveal x) == x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let hide_reveal’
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
       (HasType @x0 (FStar.IFC.sl uu___82))
       (HasType @x1 (FStar.IFC.lattice_element uu___82 @x0))
       (HasType @x2 (Tm_type uu___83))
       (HasType @x3 (FStar.IFC.protected uu___82 uu___83 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.IFC.fst(23,30-23,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.IFC.fsti(93,12-93,34); use=FStar.IFC.fst(23,30-23,32)
              (or
               label_2
               ;; def=FStar.IFC.fsti(93,12-93,34); use=FStar.IFC.fst(23,30-23,32)
               (=
                (FStar.IFC.hide
                 uu___82
                 uu___83
                 @x0
                 @x1
                 @x2
                 (FStar.IFC.reveal uu___82 uu___83 @x0 @x1 @x2 @x3))
                @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(23,30-23,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(23,30-23,32)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(23,30-23,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.IFC.fst(23,30-23,32)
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

; QUERY ID: (FStar.IFC.hide_reveal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Lemma: FStar.IFC.hide_reveal
;;; Fact-ids: Name FStar.IFC.hide_reveal; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4)))
     ;; def=FStar.IFC.fsti(93,12-93,34); use=FStar.IFC.fst(23,4-23,15)
     (= (FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 (FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5)) @x5))
    :pattern ((FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.IFC.hide_reveal))
  :named lemma_FStar.IFC.hide_reveal))
(push) ;; push{1
; universe local constant
(declare-fun uu___86 () Universe)
; universe local constant
(declare-fun uu___87 () Universe)
; universe local constant
(declare-fun uu___88 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fst(25,4-25,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
  :named refinement_kinding_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fst(25,4-25,7)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.IFC.fsti(108,77-108,90); use=FStar.IFC.fst(25,4-25,7)
      (= @x1 (FStar.IFC.reveal @u3 @u2 @x4 @x5 @x6 @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
  :named refinement_interpretation_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
; haseq for Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fst(25,4-25,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
  :named haseqTm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
; y: a{y == reveal x} -> b
(declare-fun
 Tm_arrow_e67364ef38b1671ee93a9bdaf00737be
 (Universe Universe Term Term Term Term Term Universe)
 Term)
; kinding_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fst(25,4-25,13)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@u7 Universe))
   (! (HasType
     (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
     (Tm_type (U_max @u0 @u7)))
    :pattern
     ((HasType
       (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u0 @u1 @x2 @x3 @x4 @x5 @x6 @u7)
       (Tm_type (U_max @u0 @u7))))
    :qid kinding_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
  :named kinding_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fst(25,4-25,13)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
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
      (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u2 @u3 @x4 @x5 @x6 @x7 @x8 @u9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u2 @u3 @x4 @x5 @x6 @x7 @x8 @u9)))
    :qid FStar.IFC_pre_typing_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
  :named FStar.IFC_pre_typing_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
; interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fst(25,4-25,13)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fst(25,4-25,13)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u1 @u2 @x3 @x4 @x5 @x6))
         (HasType (ApplyTT @x0 @x9) @x7))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.IFC_interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8)))
    :qid FStar.IFC_interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
  :named FStar.IFC_interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (sl: FStar.IFC.sl)
;   (l: FStar.IFC.lattice_element sl)
;   (x: FStar.IFC.protected l a)
;   (f: (y: a{y == FStar.IFC.reveal x} -> b)).
;   (* - Could not prove post-condition *)
;   x == FStar.IFC.reveal x /\
;   (forall (any_result: FStar.IFC.protected l a).
;       x == any_result ==>
;       (forall (any_result: b).
;           f x == any_result ==> FStar.IFC.reveal (f x) == f (FStar.IFC.reveal x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let map’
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
       (HasType @x0 (Tm_type uu___86))
       (HasType @x1 (Tm_type uu___87))
       (HasType @x2 (FStar.IFC.sl uu___88))
       (HasType @x3 (FStar.IFC.lattice_element uu___88 @x2))
       (HasType @x4 (FStar.IFC.protected uu___88 uu___86 @x2 @x3 @x0))
       (HasType
        @x5
        (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be uu___86 uu___88 @x2 @x3 @x0 @x4 @x1 uu___87)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.IFC.fst(25,27-25,30)
      (and
       ;; def=FStar.IFC.fsti(108,77-108,90); use=FStar.IFC.fst(25,29-25,30)
       (or
        label_1
        ;; def=FStar.IFC.fsti(108,77-108,90); use=FStar.IFC.fst(25,29-25,30)
        (= @x4 (FStar.IFC.reveal uu___88 uu___86 @x2 @x3 @x0 @x4)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.IFC.fst(25,27-25,30)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (FStar.IFC.protected uu___88 uu___86 @x2 @x3 @x0))
           ;; def=FStar.IFC.fsti(108,72-108,73); use=FStar.IFC.fst(25,27-25,30)
           (= @x4 @x6))
          ;; def=Prims.fst(419,66-419,102); use=FStar.IFC.fst(25,27-25,30)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 @x1)
              ;; def=FStar.IFC.fsti(109,10-109,55); use=FStar.IFC.fst(25,27-25,30)
              (= (ApplyTT @x5 @x4) @x7))
             ;; def=FStar.IFC.fsti(109,29-109,53); use=FStar.IFC.fst(25,27-25,30)
             (or
              label_2
              ;; def=FStar.IFC.fsti(109,29-109,53); use=FStar.IFC.fst(25,27-25,30)
              (=
               (FStar.IFC.reveal uu___88 uu___87 @x2 @x3 @x1 (ApplyTT @x5 @x4))
               (ApplyTT @x5 (FStar.IFC.reveal uu___88 uu___86 @x2 @x3 @x0 @x4)))))
            :qid @query.2)))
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

; QUERY ID: (FStar.IFC.map, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IFC.__proj__SemiLattice__item__lub (Universe Term) Term)
(declare-fun FStar.IFC.__proj__SemiLattice__item__lub@tok (Universe) Term)
; projectee: semilattice   -> f:     (_: projectee.carrier -> _: projectee.carrier -> projectee.carrier)       {associative f /\ commutative f /\ idempotent f}
(declare-fun Tm_arrow_923d585f3a6afaae5f70fe07ea518962 (Universe) Term)
; _: projectee.carrier -> _: projectee.carrier -> projectee.carrier
(declare-fun Tm_arrow_ab8d29586078169f0e2268468360baa8 (Universe Term) Term)
(declare-fun Tm_refine_e395ab880c61cff9563b630f9d2fa7bd (Universe Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.IFC.lub; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_cd905f0e7de3c9534d127558429ad02f))
  :named @kick_partial_app_cd905f0e7de3c9534d127558429ad02f))
; interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-58,95); use=FStar.IFC.fsti(54,5-58,95)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u1))
     (and
      ;; def=FStar.IFC.fsti(54,5-58,95); use=FStar.IFC.fsti(54,5-58,95)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.IFC.semilattice @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.IFC_interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u1)))
    :qid FStar.IFC_interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
  :named FStar.IFC_interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
; interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u1 @x2))
     (and
      ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2))
          (HasType @x4 (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8.1))
      (IsTotFun @x0)
      ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u1 @x2)))
    :qid FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8))
  :named FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8))
; function token typing
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0)
     (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u0))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub@tok @u0))
    :qid function_token_typing_FStar.IFC.__proj__SemiLattice__item__lub))
  :named function_token_typing_FStar.IFC.__proj__SemiLattice__item__lub))
; kinding_Tm_arrow_923d585f3a6afaae5f70fe07ea518962
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-58,95); use=FStar.IFC.fsti(54,5-58,95)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
  :named kinding_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
; kinding_Tm_arrow_ab8d29586078169f0e2268468360baa8
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_ab8d29586078169f0e2268468360baa8))
  :named kinding_Tm_arrow_ab8d29586078169f0e2268468360baa8))
; Projector equation
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1) (FStar.IFC.SemiLattice_@lub @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid proj_equation_FStar.IFC.SemiLattice_@lub))
  :named proj_equation_FStar.IFC.SemiLattice_@lub))
; refinement_interpretation
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u2 @x3))
      ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
      (Valid
       ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
       (FStar.IFC.associative @u2 (FStar.IFC.__proj__SemiLattice__item__carrier @u2 @x3) @x1))
      ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
      (Valid
       ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
       (FStar.IFC.commutative @u2 (FStar.IFC.__proj__SemiLattice__item__carrier @u2 @x3) @x1))
      ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
      (Valid
       ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
       (FStar.IFC.idempotent @u2 (FStar.IFC.__proj__SemiLattice__item__carrier @u2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
  :named refinement_interpretation_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
; refinement kinding
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
  :named refinement_kinding_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
; Name-token correspondence
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1)
       (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
      :pattern ((ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
      :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
      :qid token_correspondence_FStar.IFC.__proj__SemiLattice__item__lub.1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub@tok @u0))
    :qid token_correspondence_FStar.IFC.__proj__SemiLattice__item__lub))
  :named token_correspondence_FStar.IFC.__proj__SemiLattice__item__lub))
; free var typing
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.IFC.semilattice @u0))
     (HasType
      (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
      (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1)))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid typing_FStar.IFC.__proj__SemiLattice__item__lub))
  :named typing_FStar.IFC.__proj__SemiLattice__item__lub))
(push) ;; push{1
; universe local constant
(declare-fun uu___85 () Universe)
; universe local constant
(declare-fun uu___86 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_4833a8bab4873941c6d485c2732141ae))
  :named @kick_partial_app_4833a8bab4873941c6d485c2732141ae))
; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l1: FStar.IFC.lattice_element sl)
;   (l2: FStar.IFC.lattice_element sl)
;   (a: Type)
;   (x: FStar.IFC.protected l1 (FStar.IFC.protected l2 a)).
;   (* - Could not prove post-condition *) FStar.IFC.reveal x == FStar.IFC.reveal (FStar.IFC.reveal x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let join’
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
       (HasType @x0 (FStar.IFC.sl uu___85))
       (HasType @x1 (FStar.IFC.lattice_element uu___85 @x0))
       (HasType @x2 (FStar.IFC.lattice_element uu___85 @x0))
       (HasType @x3 (Tm_type uu___86))
       (HasType
        @x4
        (FStar.IFC.protected
         uu___85
         uu___86
         @x0
         @x1
         (FStar.IFC.protected uu___85 uu___86 @x0 @x2 @x3))))
      ;; def=FStar.IFC.fsti(115,41-115,70); use=FStar.IFC.fst(26,28-26,29)
      (or
       label_1
       ;; def=FStar.IFC.fsti(115,41-115,70); use=FStar.IFC.fst(26,28-26,29)
       (=
        (FStar.IFC.reveal
         uu___85
         uu___86
         @x0
         (FStar.Ghost.hide
          uu___85
          (FStar.IFC.__proj__SemiLattice__item__carrier
           uu___85
           (FStar.Ghost.reveal (U_succ uu___85) (FStar.IFC.semilattice uu___85) @x0))
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___85)
             (FStar.Ghost.reveal (U_succ uu___85) (FStar.IFC.semilattice uu___85) @x0))
            (FStar.Ghost.reveal
             uu___85
             (FStar.IFC.__proj__SemiLattice__item__carrier
              uu___85
              (FStar.Ghost.reveal (U_succ uu___85) (FStar.IFC.semilattice uu___85) @x0))
             @x1))
           (FStar.Ghost.reveal
            uu___85
            (FStar.IFC.__proj__SemiLattice__item__carrier
             uu___85
             (FStar.Ghost.reveal (U_succ uu___85) (FStar.IFC.semilattice uu___85) @x0))
            @x2)))
         @x3
         @x4)
        (FStar.IFC.reveal
         uu___85
         uu___86
         @x0
         @x2
         @x3
         (FStar.IFC.reveal
          uu___85
          uu___86
          @x0
          @x1
          (FStar.IFC.protected uu___85 uu___86 @x0 @x2 @x3)
          @x4)))))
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

; QUERY ID: (FStar.IFC.join, 1)
; STATUS: unsat
