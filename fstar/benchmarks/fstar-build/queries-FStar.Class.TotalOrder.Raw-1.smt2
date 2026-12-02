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
(declare-fun FStar.Class.TotalOrder.Raw.Mktotalorder (Universe Term Term) Term)
; Projector
(declare-fun FStar.Class.TotalOrder.Raw.Mktotalorder_@0 (Term) Universe)
; Projector
(declare-fun FStar.Class.TotalOrder.Raw.Mktotalorder_@a (Term) Term)
; Projector
(declare-fun FStar.Class.TotalOrder.Raw.Mktotalorder_@compare (Term) Term)
(declare-fun FStar.Class.TotalOrder.Raw.raw_comparator (Universe Term) Term)
; Constructor
(declare-fun FStar.Class.TotalOrder.Raw.totalorder (Universe Term) Term)
; token
(declare-fun FStar.Class.TotalOrder.Raw.totalorder@tok (Universe) Term)
; Constructor
(declare-fun FStar.Order.Eq () Term)
; data constructor proxy: FStar.Order.Eq
(declare-fun FStar.Order.Eq@tok () Term)
; Constructor
(declare-fun FStar.Order.Gt () Term)
; data constructor proxy: FStar.Order.Gt
(declare-fun FStar.Order.Gt@tok () Term)
; Constructor
(declare-fun FStar.Order.Lt () Term)
; data constructor proxy: FStar.Order.Lt
(declare-fun FStar.Order.Lt@tok () Term)
; Constructor
(declare-fun FStar.Order.order () Term)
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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
; _: 'a -> _: 'a -> order
(declare-fun Tm_arrow_27cc418849843b85d0602c792e95b965 (Term Universe) Term)
; Discriminator definition
(define-fun is-FStar.Class.TotalOrder.Raw.Mktotalorder ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 117)
  (=
   __@x0
   (FStar.Class.TotalOrder.Raw.Mktotalorder
    (FStar.Class.TotalOrder.Raw.Mktotalorder_@0 __@x0)
    (FStar.Class.TotalOrder.Raw.Mktotalorder_@a __@x0)
    (FStar.Class.TotalOrder.Raw.Mktotalorder_@compare __@x0)))))
; Discriminator definition
(define-fun is-FStar.Order.Eq ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Order.Eq)))
; Discriminator definition
(define-fun is-FStar.Order.Gt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 111) (= __@x0 FStar.Order.Gt)))
; Discriminator definition
(define-fun is-FStar.Order.Lt ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 107) (= __@x0 FStar.Order.Lt)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: Name FStar.Order.compare_option; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2))
     (and
      ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.1))
      (IsTotFun @x0)
      ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u2)))
    :qid FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named FStar.Order_interpretation_Tm_arrow_27cc418849843b85d0602c792e95b965))
; Assumption: FStar.Order.order__uu___haseq
;;; Fact-ids: Name FStar.Order.order__uu___haseq; Namespace FStar.Order
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Order.order)) :named assumption_FStar.Order.order__uu___haseq))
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
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 117 (Term_constr_id (FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2)))
    :pattern ((FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Class.TotalOrder.Raw.Mktotalorder))
  :named constructor_distinct_FStar.Class.TotalOrder.Raw.Mktotalorder))
; Constructor distinct
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 110 (Term_constr_id (FStar.Class.TotalOrder.Raw.totalorder @u0 @x1)))
    :pattern ((FStar.Class.TotalOrder.Raw.totalorder @u0 @x1))
    :qid constructor_distinct_FStar.Class.TotalOrder.Raw.totalorder))
  :named constructor_distinct_FStar.Class.TotalOrder.Raw.totalorder))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 109 (Term_constr_id FStar.Order.Eq)) :named constructor_distinct_FStar.Order.Eq))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 111 (Term_constr_id FStar.Order.Gt)) :named constructor_distinct_FStar.Order.Gt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 107 (Term_constr_id FStar.Order.Lt)) :named constructor_distinct_FStar.Order.Lt))
; Constructor distinct
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= 101 (Term_constr_id FStar.Order.order)) :named constructor_distinct_FStar.Order.order))
; data constructor typing elim
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.TotalOrder.Raw.Mktotalorder @u1 @x2 @x3)
      (FStar.Class.TotalOrder.Raw.totalorder @u1 @x4))
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.TotalOrder.Raw.raw_comparator @u1 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.TotalOrder.Raw.Mktotalorder @u1 @x2 @x3)
       (FStar.Class.TotalOrder.Raw.totalorder @u1 @x4)))
    :qid data_elim_FStar.Class.TotalOrder.Raw.Mktotalorder))
  :named data_elim_FStar.Class.TotalOrder.Raw.Mktotalorder))
; data constructor typing intro
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Class.TotalOrder.Raw.raw_comparator @u1 @x2)))
     (HasTypeFuel
      @u0
      (FStar.Class.TotalOrder.Raw.Mktotalorder @u1 @x2 @x3)
      (FStar.Class.TotalOrder.Raw.totalorder @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Class.TotalOrder.Raw.Mktotalorder @u1 @x2 @x3)
       (FStar.Class.TotalOrder.Raw.totalorder @u1 @x2)))
    :qid data_typing_intro_FStar.Class.TotalOrder.Raw.Mktotalorder@tok))
  :named data_typing_intro_FStar.Class.TotalOrder.Raw.Mktotalorder@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Eq FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Eq FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Eq@tok))
  :named data_typing_intro_FStar.Order.Eq@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Gt FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Gt FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Gt@tok))
  :named data_typing_intro_FStar.Order.Gt@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Order.Lt FStar.Order.order)
    :pattern ((HasTypeFuel @u0 FStar.Order.Lt FStar.Order.order))
    :qid data_typing_intro_FStar.Order.Lt@tok))
  :named data_typing_intro_FStar.Order.Lt@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Eq@tok FStar.Order.Eq) :named equality_tok_FStar.Order.Eq@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Gt@tok FStar.Order.Gt) :named equality_tok_FStar.Order.Gt@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (= FStar.Order.Lt@tok FStar.Order.Lt) :named equality_tok_FStar.Order.Lt@tok))
; Equation for FStar.Class.TotalOrder.Raw.raw_comparator
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.raw_comparator; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(25,4-25,18); use=FStar.Class.TotalOrder.Raw.fst(25,4-25,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.raw_comparator @u0 @x1)
     (Tm_arrow_27cc418849843b85d0602c792e95b965 @x1 @u0))
    :pattern ((FStar.Class.TotalOrder.Raw.raw_comparator @u0 @x1))
    :qid equation_FStar.Class.TotalOrder.Raw.raw_comparator))
  :named equation_FStar.Class.TotalOrder.Raw.raw_comparator))
; fresh token
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! (forall ((@u0 Universe))
   (! (= 111 (Term_constr_id (FStar.Class.TotalOrder.Raw.totalorder@tok @u0)))
    :pattern ((FStar.Class.TotalOrder.Raw.totalorder@tok @u0))
    :qid fresh_token_FStar.Class.TotalOrder.Raw.totalorder@tok))
  :named fresh_token_FStar.Class.TotalOrder.Raw.totalorder@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Class.TotalOrder.Raw.totalorder @u2 @x3))
     (and
      (is-FStar.Class.TotalOrder.Raw.Mktotalorder @x1)
      (= @u2 (FStar.Class.TotalOrder.Raw.Mktotalorder_@0 @x1))
      (= @x3 (FStar.Class.TotalOrder.Raw.Mktotalorder_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Class.TotalOrder.Raw.totalorder @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Class.TotalOrder.Raw.totalorder))
  :named fuel_guarded_inversion_FStar.Class.TotalOrder.Raw.totalorder))
; inversion axiom
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,5-19,10); use=FStar.Order.fst(19,5-19,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Order.order)
     (or (is-FStar.Order.Lt @x1) (is-FStar.Order.Eq @x1) (is-FStar.Order.Gt @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Order.order))
    :qid fuel_guarded_inversion_FStar.Order.order))
  :named fuel_guarded_inversion_FStar.Order.order))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! (and
   ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Class.TotalOrder.Raw.totalorder@tok @u0))
     :pattern ((FStar.Class.TotalOrder.Raw.totalorder@tok @u0))
     :qid kinding_FStar.Class.TotalOrder.Raw.totalorder@tok))
   ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Class.TotalOrder.Raw.totalorder @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Class.TotalOrder.Raw.totalorder @u0 @x1))
     :qid kinding_FStar.Class.TotalOrder.Raw.totalorder@tok.1)))
  :named kinding_FStar.Class.TotalOrder.Raw.totalorder@tok))
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.order (Tm_type U_zero)) :named kinding_FStar.Order.order@tok))
; kinding_Tm_arrow_27cc418849843b85d0602c792e95b965
;;; Fact-ids: Name FStar.Order.compare_option; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(80,34-80,66); use=FStar.Order.fst(80,22-81,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_27cc418849843b85d0602c792e95b965 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
  :named kinding_Tm_arrow_27cc418849843b85d0602c792e95b965))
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
; Projection inverse
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.Mktotalorder_@0
      (FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2))
     @u0)
    :pattern ((FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.TotalOrder.Raw.Mktotalorder_@0))
  :named projection_inverse_FStar.Class.TotalOrder.Raw.Mktotalorder_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.Mktotalorder_@a
      (FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2))
     @x1)
    :pattern ((FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.TotalOrder.Raw.Mktotalorder_@a))
  :named projection_inverse_FStar.Class.TotalOrder.Raw.Mktotalorder_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.Mktotalorder_@compare
      (FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2))
     @x2)
    :pattern ((FStar.Class.TotalOrder.Raw.Mktotalorder @u0 @x1 @x2))
    :qid projection_inverse_FStar.Class.TotalOrder.Raw.Mktotalorder_@compare))
  :named projection_inverse_FStar.Class.TotalOrder.Raw.Mktotalorder_@compare))
; subterm ordering
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Class.TotalOrder.Raw.Mktotalorder @u1 @x2 @x3)
      (FStar.Class.TotalOrder.Raw.totalorder @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Class.TotalOrder.Raw.Mktotalorder @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Class.TotalOrder.Raw.Mktotalorder @u1 @x2 @x3)
       (FStar.Class.TotalOrder.Raw.totalorder @u1 @x4)))
    :qid subterm_ordering_FStar.Class.TotalOrder.Raw.Mktotalorder))
  :named subterm_ordering_FStar.Class.TotalOrder.Raw.Mktotalorder))
; name-token correspondence
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder; Namespace FStar.Class.TotalOrder.Raw; Name FStar.Class.TotalOrder.Raw.Mktotalorder; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-27,16); use=FStar.Class.TotalOrder.Raw.fst(27,6-27,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Class.TotalOrder.Raw.totalorder@tok @u0) @x1)
     (FStar.Class.TotalOrder.Raw.totalorder @u0 @x1))
    :pattern ((ApplyTT (FStar.Class.TotalOrder.Raw.totalorder@tok @u0) @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.totalorder @u0 @x1))
    :qid token_correspondence_FStar.Class.TotalOrder.Raw.totalorder@tok))
  :named token_correspondence_FStar.Class.TotalOrder.Raw.totalorder@tok))
; free var typing
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.raw_comparator; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(25,4-25,18); use=FStar.Class.TotalOrder.Raw.fst(25,4-25,18)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Class.TotalOrder.Raw.raw_comparator @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Class.TotalOrder.Raw.raw_comparator @u0 @x1))
    :qid typing_FStar.Class.TotalOrder.Raw.raw_comparator))
  :named typing_FStar.Class.TotalOrder.Raw.raw_comparator))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Eq@tok FStar.Order.order) :named typing_tok_FStar.Order.Eq@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Gt@tok FStar.Order.order) :named typing_tok_FStar.Order.Gt@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Order.order; Namespace FStar.Order; Name FStar.Order.Lt; Namespace FStar.Order; Name FStar.Order.Eq; Namespace FStar.Order; Name FStar.Order.Gt; Namespace FStar.Order
(assert
 (! (HasType FStar.Order.Lt@tok FStar.Order.order) :named typing_tok_FStar.Order.Lt@tok))
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (_: FStar.Class.TotalOrder.Raw.totalorder t) (x: t) (y: t).
;   (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Less’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (FStar.Class.TotalOrder.Raw.totalorder uu___36 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(32,28-32,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(32,28-32,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(32,28-32,30)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.op_Less, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (_: FStar.Class.TotalOrder.Raw.totalorder t) (x: t) (y: t).
;   (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Greater’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (FStar.Class.TotalOrder.Raw.totalorder uu___36 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(35,28-35,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(35,28-35,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(35,28-35,30)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.op_Greater, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (_: FStar.Class.TotalOrder.Raw.totalorder t) (x: t) (y: t).
;   (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Equals’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (FStar.Class.TotalOrder.Raw.totalorder uu___36 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(38,28-38,30)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(38,28-38,30)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(38,28-38,30)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.op_Equals, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (_: FStar.Class.TotalOrder.Raw.totalorder t) (x: t) (y: t).
;   (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Less_Equals’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (FStar.Class.TotalOrder.Raw.totalorder uu___36 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(41,30-41,32)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(41,30-41,32)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(41,30-41,32)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.op_Less_Equals, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (_: FStar.Class.TotalOrder.Raw.totalorder t) (x: t) (y: t).
;   (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Greater_Equals’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (FStar.Class.TotalOrder.Raw.totalorder uu___36 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(44,30-44,32)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(44,30-44,32)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(44,30-44,32)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.op_Greater_Equals, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (t: Type) (_: FStar.Class.TotalOrder.Raw.totalorder t) (x: t) (y: t).
;   (* - Could not prove post-condition *) Prims.hasEq FStar.Order.order
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Less_Greater’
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
       (HasType @x0 (Tm_type uu___36))
       (HasType @x1 (FStar.Class.TotalOrder.Raw.totalorder uu___36 @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0))
      ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(47,30-47,32)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(47,30-47,32)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.Class.TotalOrder.Raw.fst(47,30-47,32)
        (Prims.hasEq U_zero FStar.Order.order))))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.op_Less_Greater, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare
 (Universe Term Term)
 Term)
(declare-fun FStar.Class.TotalOrder.Raw.compare (Universe Term) Term)
(declare-fun FStar.Class.TotalOrder.Raw.compare@tok (Universe) Term)
(declare-fun FStar.Order.uu___is_Eq (Term) Term)
(declare-fun FStar.Order.uu___is_Gt (Term) Term)
(declare-fun FStar.Order.uu___is_Lt (Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d (Universe Term) Term)
; {| projectee: totalorder a |} -> raw_comparator a
(declare-fun Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 (Universe Term) Term)
; {| projectee: totalorder a |} -> raw_comparator a
(declare-fun Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.op_Less; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
     (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid @kick_partial_app_1fbb879e4657a5b4e4b8ff0908d16df2))
  :named @kick_partial_app_1fbb879e4657a5b4e4b8ff0908d16df2))
; interpretation_Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-28,28); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 @u1 @x2))
     (and
      ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-28,28); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Class.TotalOrder.Raw.totalorder @u1 @x2))
         (HasType (ApplyTT @x0 @x3) (FStar.Class.TotalOrder.Raw.raw_comparator @u1 @x2)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 @u1 @x2)))
    :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51))
  :named FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51))
; interpretation_Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-28,28); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d @u1))
     (and
      ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-28,28); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d @u1)))
    :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d))
  :named FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d))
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
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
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
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Eq @x0) (BoxBool (is-FStar.Order.Eq @x0)))
    :pattern ((FStar.Order.uu___is_Eq @x0))
    :qid disc_equation_FStar.Order.Eq))
  :named disc_equation_FStar.Order.Eq))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Gt @x0) (BoxBool (is-FStar.Order.Gt @x0)))
    :pattern ((FStar.Order.uu___is_Gt @x0))
    :qid disc_equation_FStar.Order.Gt))
  :named disc_equation_FStar.Order.Gt))
; Discriminator equation
;;; Fact-ids: Name FStar.Order.uu___is_Lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@x0 Term))
   (! (= (FStar.Order.uu___is_Lt @x0) (BoxBool (is-FStar.Order.Lt @x0)))
    :pattern ((FStar.Order.uu___is_Lt @x0))
    :qid disc_equation_FStar.Order.Lt))
  :named disc_equation_FStar.Order.Lt))
; Equation for FStar.Class.TotalOrder.Raw.compare
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(28,2-28,9); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
     (Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d @u0 @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid equation_FStar.Class.TotalOrder.Raw.compare))
  :named equation_FStar.Class.TotalOrder.Raw.compare))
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
; function token typing
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(28,2-28,9); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Class.TotalOrder.Raw.compare@tok @u0)
     (Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d @u0))
    :pattern ((FStar.Class.TotalOrder.Raw.compare@tok @u0))
    :qid function_token_typing_FStar.Class.TotalOrder.Raw.compare))
  :named function_token_typing_FStar.Class.TotalOrder.Raw.compare))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; interpretation_Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,0-29,1); use=FStar.Class.TotalOrder.Raw.fst(27,0-29,1)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d @u1 @x2) @x0)
     (FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare @u1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d @u1 @x2) @x0))
    :qid interpretation_Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d))
  :named interpretation_Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d))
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
; kinding_Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-28,28); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51))
  :named kinding_Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51))
; kinding_Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,6-28,28); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d))
  :named kinding_Tm_arrow_bc0ff1a061a65562bbe5fe7fc5f26b4d))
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
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(28,2-28,9); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare @u0 @x1 @x2)
     (FStar.Class.TotalOrder.Raw.Mktotalorder_@compare @x2))
    :pattern ((FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare @u0 @x1 @x2))
    :qid proj_equation_FStar.Class.TotalOrder.Raw.Mktotalorder_@compare))
  :named proj_equation_FStar.Class.TotalOrder.Raw.Mktotalorder_@compare))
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
; Name-token correspondence
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(28,2-28,9); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.TotalOrder.Raw.fst(28,2-28,9); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1)
       (FStar.Class.TotalOrder.Raw.compare @u0 @x1))
      :pattern ((ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1))
      :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
      :qid token_correspondence_FStar.Class.TotalOrder.Raw.compare.1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare@tok @u0))
    :qid token_correspondence_FStar.Class.TotalOrder.Raw.compare))
  :named token_correspondence_FStar.Class.TotalOrder.Raw.compare))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(28,2-28,9); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Class.TotalOrder.Raw.totalorder @u0 @x1)))
     (HasType
      (FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare @u0 @x1 @x2)
      (FStar.Class.TotalOrder.Raw.raw_comparator @u0 @x1)))
    :pattern ((FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare @u0 @x1 @x2))
    :qid typing_FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare))
  :named typing_FStar.Class.TotalOrder.Raw.__proj__Mktotalorder__item__compare))
; free var typing
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(28,2-28,9); use=FStar.Class.TotalOrder.Raw.fst(28,2-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
      (Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 @u0 @x1)))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid typing_FStar.Class.TotalOrder.Raw.compare))
  :named typing_FStar.Class.TotalOrder.Raw.compare))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Eq; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,20-19,22); use=FStar.Order.fst(19,20-19,22)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Eq @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Eq @x0))
    :qid typing_FStar.Order.uu___is_Eq))
  :named typing_FStar.Order.uu___is_Eq))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Gt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,25-19,27); use=FStar.Order.fst(19,25-19,27)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Gt @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Gt @x0))
    :qid typing_FStar.Order.uu___is_Gt))
  :named typing_FStar.Order.uu___is_Gt))
; free var typing
;;; Fact-ids: Name FStar.Order.uu___is_Lt; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(19,15-19,17); use=FStar.Order.fst(19,15-19,17)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 FStar.Order.order) (HasType (FStar.Order.uu___is_Lt @x0) Prims.bool))
    :pattern ((FStar.Order.uu___is_Lt @x0))
    :qid typing_FStar.Order.uu___is_Lt))
  :named typing_FStar.Order.uu___is_Lt))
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
; typing_Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.compare; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(27,0-29,1); use=FStar.Class.TotalOrder.Raw.fst(27,0-29,1)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d @u0 @x1)
     (Tm_arrow_375fe609aacff1ed6e7823efcfbd0a51 @u0 @x1))
    :pattern ((Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d @u0 @x1))
    :qid typing_Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d))
  :named typing_Tm_abs_96a83ca2bd32ee8fc2e0f8dadd8ba65d))
(push) ;; push{1
; universe local constant
(declare-fun uu___351 () Universe)
; universe local constant
(declare-fun uu___352 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
     (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid @kick_partial_app_5dc8a7b79f2b1aded1b1d583aa875926))
  :named @kick_partial_app_5dc8a7b79f2b1aded1b1d583aa875926))


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (d1: FStar.Class.TotalOrder.Raw.totalorder a)
;   (d2: FStar.Class.TotalOrder.Raw.totalorder b).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b ==>
;     (forall (_: a & b) (_: a & b).
;         (* - Could not prove post-condition *)
;         forall (b: a) (b: b) (b: a) (b: b).
;           (_, _) == ((b, b), (b, b)) ==>
;           (forall (k: Prims.pure_post FStar.Order.order).
;               (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;               ~(Lt? (FStar.Class.TotalOrder.Raw.compare b b)) /\
;               ~(Gt? (FStar.Class.TotalOrder.Raw.compare b b)) /\
;               ~(Eq? (FStar.Class.TotalOrder.Raw.compare b b)) ==>
;               Prims.l_False))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let totalorder_pair’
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
       (HasType @x0 (Tm_type uu___351))
       (HasType @x1 (Tm_type uu___352))
       (HasType @x2 (FStar.Class.TotalOrder.Raw.totalorder uu___351 @x0))
       (HasType @x3 (FStar.Class.TotalOrder.Raw.totalorder uu___352 @x1)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Class.TotalOrder.Raw.fst(59,2-63,27)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_max uu___351 uu___352)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Class.TotalOrder.Raw.fst(59,2-63,27)
          (= @x4 (FStar.Pervasives.Native.tuple2 uu___351 uu___352 @x0 @x1)))
         ;; def=FStar.Class.TotalOrder.Raw.fst(59,2-63,27); use=FStar.Class.TotalOrder.Raw.fst(59,2-63,27)
         (forall ((@x5 Term) (@x6 Term))
          (! (implies
            (and
             (HasType @x5 (FStar.Pervasives.Native.tuple2 uu___351 uu___352 @x0 @x1))
             (HasType @x6 (FStar.Pervasives.Native.tuple2 uu___351 uu___352 @x0 @x1)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
            (forall ((@x7 Term))
             (! (implies
               (HasType @x7 @x0)
               ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
               (forall ((@x8 Term))
                (! (implies
                  (HasType @x8 @x1)
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType @x9 @x0)
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 @x1)
                         ;; def=FStar.Class.TotalOrder.Raw.fst(59,12-63,26); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
                         (=
                          (FStar.Pervasives.Native.Mktuple2
                           (U_max uu___351 uu___352)
                           (U_max uu___351 uu___352)
                           (FStar.Pervasives.Native.tuple2 uu___351 uu___352 @x0 @x1)
                           (FStar.Pervasives.Native.tuple2 uu___351 uu___352 @x0 @x1)
                           @x5
                           @x6)
                          (FStar.Pervasives.Native.Mktuple2
                           (U_max uu___351 uu___352)
                           (U_max uu___351 uu___352)
                           (FStar.Pervasives.Native.tuple2 uu___351 uu___352 @x0 @x1)
                           (FStar.Pervasives.Native.tuple2 uu___351 uu___352 @x0 @x1)
                           (FStar.Pervasives.Native.Mktuple2 uu___351 uu___352 @x0 @x1 @x7 @x8)
                           (FStar.Pervasives.Native.Mktuple2 uu___351 uu___352 @x0 @x1 @x9 @x10))))
                        ;; def=FStar.Class.TotalOrder.Raw.fst(59,2-63,27); use=FStar.Class.TotalOrder.Raw.fst(59,2-63,27)
                        (forall ((@x11 Term))
                         (! (implies
                           (and
                            (HasType @x11 (Prims.pure_post U_zero FStar.Order.order))
                            ;; def=Prims.fst(368,29-368,90); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
                            (forall ((@x12 Term))
                             (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
                              (Valid
                               ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(60,4-63,25)
                               (ApplyTT @x11 @x12))
                              :pattern ((ApplyTT @x11 @x12))
                              :qid @query.8))
                            ;; def=FStar.Class.TotalOrder.Raw.fst(60,10-60,23); use=FStar.Class.TotalOrder.Raw.fst(60,10-60,23)
                            (not
                             ;; def=FStar.Class.TotalOrder.Raw.fst(60,10-60,23); use=FStar.Class.TotalOrder.Raw.fst(60,10-60,23)
                             (BoxBool_proj_0
                              (FStar.Order.uu___is_Lt
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok uu___351) @x0)
                                  @x2)
                                 @x7)
                                @x9))))
                            ;; def=FStar.Class.TotalOrder.Raw.fst(60,10-60,23); use=FStar.Class.TotalOrder.Raw.fst(60,10-60,23)
                            (not
                             ;; def=FStar.Class.TotalOrder.Raw.fst(60,10-60,23); use=FStar.Class.TotalOrder.Raw.fst(60,10-60,23)
                             (BoxBool_proj_0
                              (FStar.Order.uu___is_Gt
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok uu___351) @x0)
                                  @x2)
                                 @x7)
                                @x9))))
                            ;; def=FStar.Class.TotalOrder.Raw.fst(60,10-60,23); use=FStar.Class.TotalOrder.Raw.fst(60,10-60,23)
                            (not
                             ;; def=FStar.Class.TotalOrder.Raw.fst(60,10-60,23); use=FStar.Class.TotalOrder.Raw.fst(60,10-60,23)
                             (BoxBool_proj_0
                              (FStar.Order.uu___is_Eq
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok uu___351) @x0)
                                  @x2)
                                 @x7)
                                @x9)))))
                           label_1)
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5)))
                 :qid @query.4)))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.totalorder_pair, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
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
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_1 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.Mktuple2_@_2 @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple2_@_2))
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
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Pervasives.Native.fst(54,33-54,35)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Pervasives.Native.fst(54,43-54,45)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple2__item___2))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___258 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (d: FStar.Class.TotalOrder.Raw.totalorder a).
;   (* - Could not prove post-condition *)
;   forall (o1: FStar.Pervasives.Native.option a) (o2: FStar.Pervasives.Native.option a).
;     (* - Could not prove post-condition *)
;     forall (k: Prims.pure_post FStar.Order.order).
;       (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;       ~(None? (o1, o2)._1 && None? (o1, o2)._2) /\ ~(None? (o1, o2)._1 && Some? (o1, o2)._2) /\
;       ~(Some? (o1, o2)._1 && None? (o1, o2)._2) /\ ~(Some? (o1, o2)._1 && Some? (o1, o2)._2) ==>
;       Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let totalorder_option’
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
      (and
       (HasType @x0 (Tm_type uu___258))
       (HasType @x1 (FStar.Class.TotalOrder.Raw.totalorder uu___258 @x0)))
      ;; def=FStar.Class.TotalOrder.Raw.fst(67,2-71,41); use=FStar.Class.TotalOrder.Raw.fst(67,2-71,41)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (FStar.Pervasives.Native.option uu___258 @x0))
          (HasType @x3 (FStar.Pervasives.Native.option uu___258 @x0)))
         ;; def=FStar.Class.TotalOrder.Raw.fst(67,2-71,41); use=FStar.Class.TotalOrder.Raw.fst(67,2-71,41)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero FStar.Order.order))
             ;; def=Prims.fst(368,29-368,90); use=FStar.Class.TotalOrder.Raw.fst(67,26-71,39)
             (forall ((@x5 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(67,26-71,39)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(67,26-71,39)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.3))
             ;; def=FStar.Class.TotalOrder.Raw.fst(68,6-68,16); use=FStar.Class.TotalOrder.Raw.fst(68,6-68,16)
             (not
              ;; def=FStar.Class.TotalOrder.Raw.fst(68,6-68,16); use=FStar.Class.TotalOrder.Raw.fst(68,6-68,16)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3))))))
             ;; def=FStar.Class.TotalOrder.Raw.fst(69,6-69,18); use=FStar.Class.TotalOrder.Raw.fst(69,6-69,18)
             (not
              ;; def=FStar.Class.TotalOrder.Raw.fst(69,6-69,18); use=FStar.Class.TotalOrder.Raw.fst(69,6-69,18)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3))))))
             ;; def=FStar.Class.TotalOrder.Raw.fst(70,6-70,18); use=FStar.Class.TotalOrder.Raw.fst(70,6-70,18)
             (not
              ;; def=FStar.Class.TotalOrder.Raw.fst(70,6-70,18); use=FStar.Class.TotalOrder.Raw.fst(70,6-70,18)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_None
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3))))))
             ;; def=FStar.Class.TotalOrder.Raw.fst(71,6-71,22); use=FStar.Class.TotalOrder.Raw.fst(71,6-71,22)
             (not
              ;; def=FStar.Class.TotalOrder.Raw.fst(71,6-71,22); use=FStar.Class.TotalOrder.Raw.fst(71,6-71,22)
              (and
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3))))
               (BoxBool_proj_0
                (FStar.Pervasives.Native.uu___is_Some
                 uu___258
                 @x0
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___258
                  uu___258
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.option uu___258 @x0)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___258
                   uu___258
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   (FStar.Pervasives.Native.option uu___258 @x0)
                   @x2
                   @x3)))))))
            label_1)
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.totalorder_option, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder_pair; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
     (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid @kick_partial_app_baf5d9158240ac005aa1f600932a4f01))
  :named @kick_partial_app_baf5d9158240ac005aa1f600932a4f01))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder_pair; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
     (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid @kick_partial_app_def431f5ac27ba6dcfbcf61f3070a8a9))
  :named @kick_partial_app_def431f5ac27ba6dcfbcf61f3070a8a9))
; kick_partial_app
;;; Fact-ids: Name FStar.Class.TotalOrder.Raw.totalorder_option; Namespace FStar.Class.TotalOrder.Raw
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
     (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid @kick_partial_app_df67dc404ec4029c82974b7c6d37ea31))
  :named @kick_partial_app_df67dc404ec4029c82974b7c6d37ea31))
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
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 @x2) (Prims.eq2 @u0 @x1 @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Prims.op_Equals_Equals_Equals))
  :named defn_equation_Prims.op_Equals_Equals_Equals))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
     ;; def=Prims.fst(466,49-466,65); use=Prims.fst(466,49-466,65)
     (and
      ;; def=Prims.fst(466,49-466,55); use=Prims.fst(466,49-466,55)
      (= @x1 @x2)
      ;; def=Prims.fst(466,59-466,65); use=Prims.fst(466,59-466,65)
      (= @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid equation_Prims.op_Equals_Equals_Equals))
  :named equation_Prims.op_Equals_Equals_Equals))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Prims.list@tok @u0) @x1) (Prims.list @u0 @x1))
    :pattern ((ApplyTT (Prims.list@tok @u0) @x1))
    :pattern ((Prims.list @u0 @x1))
    :qid token_correspondence_Prims.list@tok))
  :named token_correspondence_Prims.list@tok))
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
; free var typing
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x2))
     (HasType (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid typing_Prims.op_Equals_Equals_Equals))
  :named typing_Prims.op_Equals_Equals_Equals))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Cons @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Cons))
  :named typing_Prims.uu___is_Cons))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Nil @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Nil))
  :named typing_Prims.uu___is_Nil))
(push) ;; push{1
; universe local constant
(declare-fun uu___458 () Universe)
; a : Type (Type)
(declare-fun x_079cb1cd226e21ac04a730b512ed1cd5_1 () Term)
; binder_x_079cb1cd226e21ac04a730b512ed1cd5_1
;;; Fact-ids: 
(assert
 (! (HasType x_079cb1cd226e21ac04a730b512ed1cd5_1 (Tm_type uu___458))
  :named binder_x_079cb1cd226e21ac04a730b512ed1cd5_1))
; d : FStar.Class.TotalOrder.Raw.totalorder a (FStar.Class.TotalOrder.Raw.totalorder a)
(declare-fun x_847718726932f2f972fcdaaae4013265_2 () Term)
; binder_x_847718726932f2f972fcdaaae4013265_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_847718726932f2f972fcdaaae4013265_2
   (FStar.Class.TotalOrder.Raw.totalorder uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1))
  :named binder_x_847718726932f2f972fcdaaae4013265_2))
; l1 : Prims.list a (Prims.list a)
(declare-fun x_c5c9cd9385fd3ce839094d1517922812_3 () Term)
; binder_x_c5c9cd9385fd3ce839094d1517922812_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_c5c9cd9385fd3ce839094d1517922812_3
   (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1))
  :named binder_x_c5c9cd9385fd3ce839094d1517922812_3))
; l2 : Prims.list a (Prims.list a)
(declare-fun x_c5c9cd9385fd3ce839094d1517922812_4 () Term)
; binder_x_c5c9cd9385fd3ce839094d1517922812_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_c5c9cd9385fd3ce839094d1517922812_4
   (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1))
  :named binder_x_c5c9cd9385fd3ce839094d1517922812_4))
(declare-fun Tm_refine_8dd2473c1464708b59ce8e32d7b837da (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-84,41); use=FStar.Class.TotalOrder.Raw.fst(74,30-84,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8dd2473c1464708b59ce8e32d7b837da))
  :named refinement_kinding_Tm_refine_8dd2473c1464708b59ce8e32d7b837da))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-84,41); use=FStar.Class.TotalOrder.Raw.fst(74,30-84,41)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-84,41); use=FStar.Class.TotalOrder.Raw.fst(74,30-84,41)
      ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-84,41); use=FStar.Class.TotalOrder.Raw.fst(74,30-84,41)
      (or
       ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
       (Valid
        ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
        (Prims.precedes
         @u2
         @u2
         (FStar.Class.TotalOrder.Raw.totalorder @u2 @x3)
         (FStar.Class.TotalOrder.Raw.totalorder @u2 x_079cb1cd226e21ac04a730b512ed1cd5_1)
         @x4
         x_847718726932f2f972fcdaaae4013265_2))
       ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-84,41); use=FStar.Class.TotalOrder.Raw.fst(74,30-84,41)
       (and
        ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-74,31); use=FStar.Class.TotalOrder.Raw.fst(74,30-74,31)
        (Valid
         ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-74,31); use=FStar.Class.TotalOrder.Raw.fst(74,30-74,31)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Class.TotalOrder.Raw.totalorder @u2 @x3)
          (FStar.Class.TotalOrder.Raw.totalorder @u2 x_079cb1cd226e21ac04a730b512ed1cd5_1)
          @x4
          x_847718726932f2f972fcdaaae4013265_2))
        ;; def=FStar.Class.TotalOrder.Raw.fst(75,6-84,41); use=FStar.Class.TotalOrder.Raw.fst(75,6-84,41)
        (or
         ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
         (Valid
          ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
          (Prims.precedes
           @u2
           @u2
           (Prims.list @u2 @x3)
           (Prims.list @u2 x_079cb1cd226e21ac04a730b512ed1cd5_1)
           @x5
           x_c5c9cd9385fd3ce839094d1517922812_3))
         ;; def=FStar.Class.TotalOrder.Raw.fst(75,6-84,41); use=FStar.Class.TotalOrder.Raw.fst(75,6-84,41)
         (and
          ;; def=FStar.Class.TotalOrder.Raw.fst(75,6-75,8); use=FStar.Class.TotalOrder.Raw.fst(75,6-75,8)
          (Valid
           ;; def=FStar.Class.TotalOrder.Raw.fst(75,6-75,8); use=FStar.Class.TotalOrder.Raw.fst(75,6-75,8)
           (Prims.op_Equals_Equals_Equals
            @u2
            (Prims.list @u2 @x3)
            (Prims.list @u2 x_079cb1cd226e21ac04a730b512ed1cd5_1)
            @x5
            x_c5c9cd9385fd3ce839094d1517922812_3))
          ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
          (Valid
           ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
           (Prims.precedes
            @u2
            @u2
            (Prims.list @u2 @x3)
            (Prims.list @u2 x_079cb1cd226e21ac04a730b512ed1cd5_1)
            @x1
            x_c5c9cd9385fd3ce839094d1517922812_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8dd2473c1464708b59ce8e32d7b837da))
  :named refinement_interpretation_Tm_refine_8dd2473c1464708b59ce8e32d7b837da))
; haseq for Tm_refine_8dd2473c1464708b59ce8e32d7b837da
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-84,41); use=FStar.Class.TotalOrder.Raw.fst(74,30-84,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8dd2473c1464708b59ce8e32d7b837da))
  :named haseqTm_refine_8dd2473c1464708b59ce8e32d7b837da))
(declare-fun FStar.Class.TotalOrder.Raw.raw_compare_lists (Universe Term Term Term Term) Term)

; d: totalorder a -> _: list a -> _: _: list a {d << d \/ d === d /\ (_ << l1 \/ _ === l1 /\ _ << l2)}   -> order
(declare-fun Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 (Universe) Term)
; kinding_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(25,40-84,41); use=FStar.Class.TotalOrder.Raw.fst(25,40-84,41)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39))
  :named kinding_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(25,40-84,41); use=FStar.Class.TotalOrder.Raw.fst(25,40-84,41)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 @u2)))
    :qid FStar.Class.TotalOrder.Raw_pre_typing_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39))
  :named FStar.Class.TotalOrder.Raw_pre_typing_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39))
; interpretation_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(25,40-84,41); use=FStar.Class.TotalOrder.Raw.fst(25,40-84,41)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 @u1))
     (and
      ;; def=FStar.Class.TotalOrder.Raw.fst(25,40-84,41); use=FStar.Class.TotalOrder.Raw.fst(25,40-84,41)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Class.TotalOrder.Raw.totalorder @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2))
          (HasType @x5 (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u1 @x2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) FStar.Order.order))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39.1))
      (IsTotFun @x0)
      ;; def=FStar.Class.TotalOrder.Raw.fst(25,40-84,41); use=FStar.Class.TotalOrder.Raw.fst(25,40-84,41)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39.2))
      ;; def=FStar.Class.TotalOrder.Raw.fst(25,40-84,41); use=FStar.Class.TotalOrder.Raw.fst(25,40-84,41)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Class.TotalOrder.Raw.totalorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39.3))
      ;; def=FStar.Class.TotalOrder.Raw.fst(25,40-84,41); use=FStar.Class.TotalOrder.Raw.fst(25,40-84,41)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Class.TotalOrder.Raw.totalorder @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 @u1)))
    :qid FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39))
  :named FStar.Class.TotalOrder.Raw_interpretation_Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39))
(declare-fun FStar.Class.TotalOrder.Raw.raw_compare_lists@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(74,8-74,25); use=FStar.Class.TotalOrder.Raw.fst(74,8-74,25)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Class.TotalOrder.Raw.fst(74,8-74,25); use=FStar.Class.TotalOrder.Raw.fst(74,8-74,25)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Class.TotalOrder.Raw.raw_compare_lists@tok @u0) @x1) @x2)
         @x3)
        @x4)
       (FStar.Class.TotalOrder.Raw.raw_compare_lists @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.Class.TotalOrder.Raw.raw_compare_lists@tok @u0) @x1) @x2)
          @x3)
         @x4))
      :pattern ((FStar.Class.TotalOrder.Raw.raw_compare_lists @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Class.TotalOrder.Raw.raw_compare_lists.1))
    :pattern ((FStar.Class.TotalOrder.Raw.raw_compare_lists@tok @u0))
    :qid token_correspondence_FStar.Class.TotalOrder.Raw.raw_compare_lists))
  :named token_correspondence_FStar.Class.TotalOrder.Raw.raw_compare_lists))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(74,8-74,25); use=FStar.Class.TotalOrder.Raw.fst(74,8-74,25)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Class.TotalOrder.Raw.raw_compare_lists@tok @u0)
     (Tm_arrow_07edf3abb7ea7ac9f3475a245db73f39 @u0))
    :pattern ((FStar.Class.TotalOrder.Raw.raw_compare_lists@tok @u0))
    :qid function_token_typing_FStar.Class.TotalOrder.Raw.raw_compare_lists))
  :named function_token_typing_FStar.Class.TotalOrder.Raw.raw_compare_lists))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Class.TotalOrder.Raw.fst(74,8-74,25); use=FStar.Class.TotalOrder.Raw.fst(74,8-74,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Class.TotalOrder.Raw.totalorder @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1))
      (HasType @x4 (Tm_refine_8dd2473c1464708b59ce8e32d7b837da @u0 @x1 @x2 @x3)))
     (HasType (FStar.Class.TotalOrder.Raw.raw_compare_lists @u0 @x1 @x2 @x3 @x4) FStar.Order.order))
    :pattern ((FStar.Class.TotalOrder.Raw.raw_compare_lists @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Class.TotalOrder.Raw.raw_compare_lists))
  :named typing_FStar.Class.TotalOrder.Raw.raw_compare_lists))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Class.TotalOrder.Raw.compare @u0 @x1)
     (ApplyTT (FStar.Class.TotalOrder.Raw.compare@tok @u0) @x1))
    :pattern ((FStar.Class.TotalOrder.Raw.compare @u0 @x1))
    :qid @kick_partial_app_41c4b4de30dbc50322726d1a1ee212bf))
  :named @kick_partial_app_41c4b4de30dbc50322726d1a1ee212bf))





; Encoding query formula : forall (k: Prims.pure_post FStar.Order.order).
;   (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) /\ ~(Nil? (l1, l2)._1 && Cons? (l1, l2)._2) /\
;     ~(Cons? (l1, l2)._1 && Nil? (l1, l2)._2) /\ ~(Cons? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;     Prims.l_False) /\
;   (~(Nil? (l1, l2)._1 && Nil? (l1, l2)._2) ==>
;     ~(Nil? (l1, l2)._1 && Cons? (l1, l2)._2) ==>
;     ~(Cons? (l1, l2)._1 && Nil? (l1, l2)._2) ==>
;     (forall (b: a) (b: Prims.list a) (b: a) (b: Prims.list a).
;         (l1, l2) == (b :: b, b :: b) ==>
;         (forall (k: Prims.pure_post FStar.Order.order).
;             (forall (x: FStar.Order.order). {:pattern Prims.guard_free (k x)} k x) ==>
;             (~(Lt? (FStar.Class.TotalOrder.Raw.compare b b)) /\
;               ~(Gt? (FStar.Class.TotalOrder.Raw.compare b b)) /\
;               ~(Eq? (FStar.Class.TotalOrder.Raw.compare b b)) ==>
;               Prims.l_False) /\
;             (~(Lt? (FStar.Class.TotalOrder.Raw.compare b b)) ==>
;               ~(Gt? (FStar.Class.TotalOrder.Raw.compare b b)) ==>
;               FStar.Class.TotalOrder.Raw.compare b b == FStar.Order.Eq ==>
;               d << d \/ (b << l1 \/ b === l1 /\ b << l2)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec raw_compare_lists’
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
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero FStar.Order.order))
       ;; def=Prims.fst(368,29-368,90); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
      (and
       (implies
        ;; def=FStar.Class.TotalOrder.Raw.fst(77,6-80,18); use=FStar.Class.TotalOrder.Raw.fst(77,6-80,18)
        (and
         ;; def=FStar.Class.TotalOrder.Raw.fst(77,6-77,12); use=FStar.Class.TotalOrder.Raw.fst(77,6-77,12)
         (not
          ;; def=FStar.Class.TotalOrder.Raw.fst(77,6-77,12); use=FStar.Class.TotalOrder.Raw.fst(77,6-77,12)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))))
         ;; def=FStar.Class.TotalOrder.Raw.fst(78,6-78,14); use=FStar.Class.TotalOrder.Raw.fst(78,6-78,14)
         (not
          ;; def=FStar.Class.TotalOrder.Raw.fst(78,6-78,14); use=FStar.Class.TotalOrder.Raw.fst(78,6-78,14)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))))
         ;; def=FStar.Class.TotalOrder.Raw.fst(79,6-79,14); use=FStar.Class.TotalOrder.Raw.fst(79,6-79,14)
         (not
          ;; def=FStar.Class.TotalOrder.Raw.fst(79,6-79,14); use=FStar.Class.TotalOrder.Raw.fst(79,6-79,14)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))))
         ;; def=FStar.Class.TotalOrder.Raw.fst(80,6-80,18); use=FStar.Class.TotalOrder.Raw.fst(80,6-80,18)
         (not
          ;; def=FStar.Class.TotalOrder.Raw.fst(80,6-80,18); use=FStar.Class.TotalOrder.Raw.fst(80,6-80,18)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4)))))))
        label_1)
       (implies
        ;; def=Prims.fst(355,18-355,39); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
        (and
         ;; def=Prims.fst(355,19-355,21); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
         (not
          ;; def=FStar.Class.TotalOrder.Raw.fst(77,6-77,12); use=FStar.Class.TotalOrder.Raw.fst(77,6-77,12)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
         (not
          ;; def=FStar.Class.TotalOrder.Raw.fst(78,6-78,14); use=FStar.Class.TotalOrder.Raw.fst(78,6-78,14)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))))
         ;; def=Prims.fst(355,19-355,21); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
         (not
          ;; def=FStar.Class.TotalOrder.Raw.fst(79,6-79,14); use=FStar.Class.TotalOrder.Raw.fst(79,6-79,14)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___1
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4))))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___458
             x_079cb1cd226e21ac04a730b512ed1cd5_1
             (FStar.Pervasives.Native.__proj__Mktuple2__item___2
              uu___458
              uu___458
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
              (FStar.Pervasives.Native.Mktuple2
               uu___458
               uu___458
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
               x_c5c9cd9385fd3ce839094d1517922812_3
               x_c5c9cd9385fd3ce839094d1517922812_4)))))))
        ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_079cb1cd226e21ac04a730b512ed1cd5_1)
           ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1))
              ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1))
                     ;; def=FStar.Class.TotalOrder.Raw.fst(76,10-80,18); use=FStar.Class.TotalOrder.Raw.fst(76,10-80,18)
                     (=
                      (FStar.Pervasives.Native.Mktuple2
                       uu___458
                       uu___458
                       (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                       (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                       x_c5c9cd9385fd3ce839094d1517922812_3
                       x_c5c9cd9385fd3ce839094d1517922812_4)
                      (FStar.Pervasives.Native.Mktuple2
                       uu___458
                       uu___458
                       (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                       (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                       (Prims.Cons uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1 @x1 @x2)
                       (Prims.Cons uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1 @x3 @x4))))
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 (Prims.pure_post U_zero FStar.Order.order))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                        (forall ((@x6 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                           (ApplyTT @x5 @x6))
                          :pattern ((ApplyTT @x5 @x6))
                          :qid @query.7)))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                       (and
                        (implies
                         ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                         (and
                          ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                          (not
                           ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                           (BoxBool_proj_0
                            (FStar.Order.uu___is_Lt
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Class.TotalOrder.Raw.compare@tok uu___458)
                                 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                                x_847718726932f2f972fcdaaae4013265_2)
                               @x1)
                              @x3))))
                          ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                          (not
                           ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                           (BoxBool_proj_0
                            (FStar.Order.uu___is_Gt
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Class.TotalOrder.Raw.compare@tok uu___458)
                                 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                                x_847718726932f2f972fcdaaae4013265_2)
                               @x1)
                              @x3))))
                          ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                          (not
                           ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                           (BoxBool_proj_0
                            (FStar.Order.uu___is_Eq
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Class.TotalOrder.Raw.compare@tok uu___458)
                                 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                                x_847718726932f2f972fcdaaae4013265_2)
                               @x1)
                              @x3)))))
                         label_2)
                        (implies
                         ;; def=Prims.fst(355,18-355,39); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                         (and
                          ;; def=Prims.fst(355,19-355,21); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                          (not
                           ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                           (BoxBool_proj_0
                            (FStar.Order.uu___is_Lt
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Class.TotalOrder.Raw.compare@tok uu___458)
                                 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                                x_847718726932f2f972fcdaaae4013265_2)
                               @x1)
                              @x3))))
                          ;; def=Prims.fst(355,19-355,21); use=FStar.Class.TotalOrder.Raw.fst(76,4-84,41)
                          (not
                           ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-81,25); use=FStar.Class.TotalOrder.Raw.fst(81,14-81,25)
                           (BoxBool_proj_0
                            (FStar.Order.uu___is_Gt
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Class.TotalOrder.Raw.compare@tok uu___458)
                                 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                                x_847718726932f2f972fcdaaae4013265_2)
                               @x1)
                              @x3))))
                          ;; def=FStar.Class.TotalOrder.Raw.fst(81,14-84,12); use=FStar.Class.TotalOrder.Raw.fst(81,14-84,12)
                          (=
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (FStar.Class.TotalOrder.Raw.compare@tok uu___458)
                               x_079cb1cd226e21ac04a730b512ed1cd5_1)
                              x_847718726932f2f972fcdaaae4013265_2)
                             @x1)
                            @x3)
                           FStar.Order.Eq@tok))
                         ;; def=FStar.Class.TotalOrder.Raw.fst(74,30-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                         (or
                          label_3
                          ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                          (Valid
                           ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                           (Prims.precedes
                            uu___458
                            uu___458
                            (FStar.Class.TotalOrder.Raw.totalorder
                             uu___458
                             x_079cb1cd226e21ac04a730b512ed1cd5_1)
                            (FStar.Class.TotalOrder.Raw.totalorder
                             uu___458
                             x_079cb1cd226e21ac04a730b512ed1cd5_1)
                            x_847718726932f2f972fcdaaae4013265_2
                            x_847718726932f2f972fcdaaae4013265_2))
                          ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                          (Valid
                           ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                           (Prims.precedes
                            uu___458
                            uu___458
                            (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                            (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                            @x2
                            x_c5c9cd9385fd3ce839094d1517922812_3))
                          ;; def=FStar.Class.TotalOrder.Raw.fst(75,6-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                          (and
                           ;; def=FStar.Class.TotalOrder.Raw.fst(75,6-75,8); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                           (Valid
                            ;; def=FStar.Class.TotalOrder.Raw.fst(75,6-75,8); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                            (Prims.op_Equals_Equals_Equals
                             uu___458
                             (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                             (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                             @x2
                             x_c5c9cd9385fd3ce839094d1517922812_3))
                           ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                           (Valid
                            ;; def=FStar.Class.TotalOrder.Raw.fst(76,4-84,41); use=FStar.Class.TotalOrder.Raw.fst(84,39-84,41)
                            (Prims.precedes
                             uu___458
                             uu___458
                             (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                             (Prims.list uu___458 x_079cb1cd226e21ac04a730b512ed1cd5_1)
                             @x4
                             x_c5c9cd9385fd3ce839094d1517922812_4)))))))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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

; QUERY ID: (FStar.Class.TotalOrder.Raw.raw_compare_lists, 1)
; STATUS: unsat
