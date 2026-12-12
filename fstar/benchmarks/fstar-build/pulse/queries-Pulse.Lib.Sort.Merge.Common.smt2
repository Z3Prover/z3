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

(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.cons (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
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
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5542e74c2098708b2a57cce4179a9c2e (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_ddd44b85040d1947cca83550b7e21966 (Term) Term)
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.NotAListLiteral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 102) (= __@x0 FStar.Stubs.Tactics.Common.NotAListLiteral)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.SKIP ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Stubs.Tactics.Common.SKIP)))
; Discriminator definition
(define-fun is-FStar.Stubs.Tactics.Common.Stop ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 121) (= __@x0 FStar.Stubs.Tactics.Common.Stop)))
; Discriminator definition
(define-fun is-FStar.Tactics.V2.Derived.Goal_not_trivial ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 112) (= __@x0 FStar.Tactics.V2.Derived.Goal_not_trivial)))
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
; Constructor base
;;; Fact-ids: Name FStar.Tactics.V2.Derived.Goal_not_trivial; Namespace FStar.Tactics.V2.Derived
(assert
 (! (implies
   (is-FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial)
   (= FStar.Tactics.V2.Derived.Goal_not_trivial FStar.Tactics.V2.Derived.Goal_not_trivial@base))
  :named constructor_base_FStar.Tactics.V2.Derived.Goal_not_trivial))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Seq.Base.cons
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Base.cons @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x2) @x3))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.cons))
  :named equation_FStar.Seq.Base.cons))
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named function_token_typing_Pulse.Lib.Core.timeless_emp))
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
; haseq for Tm_refine_444061fd0bd0053c4f27fa233082c9ca
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named haseqTm_refine_444061fd0bd0053c4f27fa233082c9ca))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_5542e74c2098708b2a57cce4179a9c2e
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; haseq for Tm_refine_ddd44b85040d1947cca83550b7e21966
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0))))
    :qid haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
  :named haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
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
; Lemma: FStar.Seq.Base.lemma_create_len
;;; Fact-ids: Name FStar.Seq.Base.lemma_create_len; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     ;; def=FStar.Seq.Base.fsti(94,11-94,36); use=FStar.Seq.Base.fsti(94,11-94,36)
     (= (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)) @x2))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_create_len))
  :named lemma_FStar.Seq.Base.lemma_create_len))
; Lemma: FStar.Seq.Base.lemma_eq_elim
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_elim; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
      (Valid
       ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Seq.Base.fsti(188,15-188,28)
       (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Seq.Base.fsti(189,14-189,22)
     (= @x2 @x3))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_elim))
  :named lemma_FStar.Seq.Base.lemma_eq_elim))
; Lemma: FStar.Seq.Base.lemma_eq_intro
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_intro; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(177,16-177,37); use=FStar.Seq.Base.fsti(177,16-177,37)
      (= (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(178,18-178,114); use=FStar.Seq.Base.fsti(178,18-178,114)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
         ;; def=FStar.Seq.Base.fsti(178,87-178,113); use=FStar.Seq.Base.fsti(178,87-178,113)
         (= (FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4)))
        :pattern ((FStar.Seq.Base.index @u0 @x1 @x2 @x4) (FStar.Seq.Base.index @u0 @x1 @x3 @x4))
        :qid lemma_FStar.Seq.Base.lemma_eq_intro.1)))
     ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(179,14-179,27); use=FStar.Seq.Base.fsti(179,14-179,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_intro))
  :named lemma_FStar.Seq.Base.lemma_eq_intro))
; Lemma: FStar.Seq.Base.lemma_eq_refl
;;; Fact-ids: Name FStar.Seq.Base.lemma_eq_refl; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      ;; def=FStar.Seq.Base.fsti(183,15-183,25); use=FStar.Seq.Base.fsti(183,15-183,25)
      (= @x2 @x3))
     ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
     (Valid
      ;; def=FStar.Seq.Base.fsti(184,14-184,27); use=FStar.Seq.Base.fsti(184,14-184,27)
      (FStar.Seq.Base.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Seq.Base.lemma_eq_refl))
  :named lemma_FStar.Seq.Base.lemma_eq_refl))
; Lemma: FStar.Seq.Base.lemma_index_app1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(150,11-150,49); use=FStar.Seq.Base.fsti(150,11-150,49)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app1))
  :named lemma_FStar.Seq.Base.lemma_index_app1))
; Lemma: FStar.Seq.Base.lemma_index_app2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3)))
     ;; def=FStar.Seq.Base.fsti(155,11-155,63); use=FStar.Seq.Base.fsti(155,11-155,63)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4)
      (FStar.Seq.Base.index
       @u0
       @x1
       @x3
       (Prims.op_Subtraction @x4 (FStar.Seq.Base.length @u0 @x1 @x2)))))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_app2))
  :named lemma_FStar.Seq.Base.lemma_index_app2))
; Lemma: FStar.Seq.Base.lemma_index_create
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_create; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
     ;; def=FStar.Seq.Base.fsti(135,11-135,38); use=FStar.Seq.Base.fsti(135,11-135,38)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4) @x3))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.create @u0 @x1 @x2 @x3) @x4))
    :qid lemma_FStar.Seq.Base.lemma_index_create))
  :named lemma_FStar.Seq.Base.lemma_index_create))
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
; Lemma: FStar.Seq.Base.lemma_len_append
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_append; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(124,11-124,58); use=FStar.Seq.Base.fsti(124,11-124,58)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
      (Prims.op_Addition (FStar.Seq.Base.length @u0 @x1 @x2) (FStar.Seq.Base.length @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.append @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_append))
  :named lemma_FStar.Seq.Base.lemma_len_append))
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
; Lemma: FStar.Seq.Properties.cons_index_slice
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x3)))
     ;; def=FStar.Seq.Properties.fsti(599,11-599,58); use=FStar.Seq.Properties.fsti(599,11-599,58)
     (=
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4)))
    :qid lemma_FStar.Seq.Properties.cons_index_slice))
  :named lemma_FStar.Seq.Properties.cons_index_slice))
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
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_Less_Bar_Greater; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(474,13-476,27); use=FStar.Tactics.V2.Derived.fst(474,25-477,8)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
  :named non_total_function_typing_Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d))
; Typing for non-total arrows
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
  :named non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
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
;;; Fact-ids: Name FStar.Tactics.MApply.termable; Namespace FStar.Tactics.MApply; Name FStar.Tactics.MApply.Mktermable; Namespace FStar.Tactics.MApply
(assert
 (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.MApply.fsti(10,16-11,25); use=FStar.Tactics.MApply.fsti(11,12-11,25)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
  :named non_total_function_typing_Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708))
; Typing for non-total arrows
;;; Fact-ids: Name FStar.Tactics.V2.Derived.discard; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Tactics.V2.Derived.fst(513,19-513,33); use=FStar.Tactics.V2.Derived.fst(513,19-513,33)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
  :named non_total_function_typing_Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(153,63-153,88); use=FStar.Seq.Base.fsti(153,63-153,88)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (Prims.op_Addition (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))))
      ;; def=FStar.Seq.Base.fsti(153,92-153,106); use=FStar.Seq.Base.fsti(153,92-153,106)
      (<= (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_interpretation_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(595,11-595,16); use=FStar.Seq.Properties.fsti(595,11-595,16)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(595,20-595,33); use=FStar.Seq.Properties.fsti(595,20-595,33)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(596,9-596,17); use=FStar.Seq.Properties.fsti(596,9-596,17)
      (= @x1 (Prims.op_Addition @x2 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2)))
    :qid refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_app2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(153,57-153,107); use=FStar.Seq.Base.fsti(153,57-153,107)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_444061fd0bd0053c4f27fa233082c9ca @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
  :named refinement_kinding_Tm_refine_444061fd0bd0053c4f27fa233082c9ca))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.append; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(58,4-58,10); use=FStar.Seq.Base.fsti(58,4-58,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.append @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.append))
  :named typing_FStar.Seq.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.cons @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.cons))
  :named typing_FStar.Seq.Base.cons))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.create; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(34,4-34,10); use=FStar.Seq.Base.fsti(34,4-34,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.nat) (HasType @x3 @x1))
     (HasType (FStar.Seq.Base.create @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.create @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.create))
  :named typing_FStar.Seq.Base.create))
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
;;; Fact-ids: Name FStar.Seq.Base.equal; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(166,4-166,9); use=FStar.Seq.Base.fsti(166,4-166,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Seq.Base.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.equal))
  :named typing_FStar.Seq.Base.equal))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(73,4-73,12); use=Pulse.Lib.Core.fsti(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.timeless @x0) Prims.prop))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid typing_Pulse.Lib.Core.timeless))
  :named typing_Pulse.Lib.Core.timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named typing_Pulse.Lib.Core.timeless_emp))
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
(declare-fun uu___234 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7b454e094049e602800b115bcaf59b2d (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,20-16,55); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b454e094049e602800b115bcaf59b2d))
  :named refinement_kinding_Tm_refine_7b454e094049e602800b115bcaf59b2d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,20-16,55); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b454e094049e602800b115bcaf59b2d @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,20-16,36); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
      (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,40-16,55); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
      (= (FStar.Seq.Properties.head @u2 @x3 @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b454e094049e602800b115bcaf59b2d @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_7b454e094049e602800b115bcaf59b2d))
  :named refinement_interpretation_Tm_refine_7b454e094049e602800b115bcaf59b2d))
; haseq for Tm_refine_7b454e094049e602800b115bcaf59b2d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,20-16,55); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_7b454e094049e602800b115bcaf59b2d))
  :named haseqTm_refine_7b454e094049e602800b115bcaf59b2d))
; Encoding query formula : forall (a: Type) (s: FStar.Seq.Base.seq a) (x: a).
;   (0 < FStar.Seq.Base.length s ==> FStar.Seq.Base.length s > 0) /\
;   (forall (any_result: Prims.prop).
;       (0 < FStar.Seq.Base.length s) /\ (FStar.Seq.Properties.head s == x) == any_result ==>
;       (0 < FStar.Seq.Base.length s ==> FStar.Seq.Base.length s > 0) /\
;       (forall (_: Prims.squash (0 < FStar.Seq.Base.length s /\ FStar.Seq.Properties.head s == x)).
;           (* - Could not prove post-condition *) 1 <= FStar.Seq.Base.length s)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       0 < FStar.Seq.Base.length s /\ FStar.Seq.Properties.head s == x /\
;       (forall (pure_result: Prims.unit).
;           FStar.Seq.Base.equal (FStar.Seq.Base.slice s 0 1) seq![x] ==> p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let seq_helper_1’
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
       (HasType @x0 (Tm_type uu___234))
       (HasType @x1 (FStar.Seq.Base.seq uu___234 @x0))
       (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,20-16,36); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
        (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length uu___234 @x0 @x1)))
        ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(16,49-16,50)
        (or
         label_1
         ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
         (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___234 @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
           (=
            (Prims.l_and
             (Prims.b2t (Prims.op_LessThan (BoxInt 0) (FStar.Seq.Base.length uu___234 @x0 @x1)))
             (Prims.eq2 uu___234 @x0 (FStar.Seq.Properties.head uu___234 @x0 @x1) @x2))
            @x3))
          ;; def=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
          (and
           (implies
            ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,20-16,36); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
            (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length uu___234 @x0 @x1)))
            ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(16,49-16,50)
            (or
             label_2
             ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
             (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___234 @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (Tm_refine_7b454e094049e602800b115bcaf59b2d uu___234 @x0 @x1 @x2))
              ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Sort.Merge.Common.fst(17,33-17,34)
              (or
               label_3
               ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
               (<=
                (BoxInt_proj_0 (BoxInt 1))
                (BoxInt_proj_0 (FStar.Seq.Base.length uu___234 @x0 @x1)))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,20-16,36); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
           (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length uu___234 @x0 @x1)))
           ;; def=Pulse.Lib.Sort.Merge.Common.fst(16,40-16,55); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
           (= (FStar.Seq.Properties.head uu___234 @x0 @x1) @x2)
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Sort.Merge.Common.fst(17,19-17,67); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
               (or
                label_5
                ;; def=Pulse.Lib.Sort.Merge.Common.fst(17,19-17,67); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
                (Valid
                 ;; def=Pulse.Lib.Sort.Merge.Common.fst(17,19-17,67); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
                 (FStar.Seq.Base.equal
                  uu___234
                  @x0
                  (FStar.Seq.Base.slice uu___234 @x0 @x1 (BoxInt 0) (BoxInt 1))
                  (FStar.Seq.Base.cons uu___234 @x0 @x2 (FStar.Seq.Base.empty uu___234 @x0))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(17,71-17,73)
                (ApplyTT @x3 @x4)))
             :qid @query.4)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x3 @x4)))
            :qid @query.5)))
         :qid @query.3))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.seq_helper_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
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
; Lemma: FStar.Seq.Properties.cons_head_tail
;;; Fact-ids: Name FStar.Seq.Properties.cons_head_tail; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(527,11-527,40); use=FStar.Seq.Properties.fsti(527,11-527,40)
     (=
      @x2
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.cons_head_tail))
  :named lemma_FStar.Seq.Properties.cons_head_tail))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___194 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7b454e094049e602800b115bcaf59b2d (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,20-20,55); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b454e094049e602800b115bcaf59b2d))
  :named refinement_kinding_Tm_refine_7b454e094049e602800b115bcaf59b2d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,20-20,55); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b454e094049e602800b115bcaf59b2d @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,20-20,36); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
      (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,40-20,55); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
      (= (FStar.Seq.Properties.head @u2 @x3 @x4) @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b454e094049e602800b115bcaf59b2d @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_7b454e094049e602800b115bcaf59b2d))
  :named refinement_interpretation_Tm_refine_7b454e094049e602800b115bcaf59b2d))
; haseq for Tm_refine_7b454e094049e602800b115bcaf59b2d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,20-20,55); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7b454e094049e602800b115bcaf59b2d @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_7b454e094049e602800b115bcaf59b2d))
  :named haseqTm_refine_7b454e094049e602800b115bcaf59b2d))
; Encoding query formula : forall (a: Type) (s: FStar.Seq.Base.seq a) (x: a).
;   (0 < FStar.Seq.Base.length s ==> FStar.Seq.Base.length s > 0) /\
;   (forall (any_result: Prims.prop).
;       (0 < FStar.Seq.Base.length s) /\ (FStar.Seq.Properties.head s == x) == any_result ==>
;       (0 < FStar.Seq.Base.length s ==> FStar.Seq.Base.length s > 0) /\
;       (forall (_: Prims.squash (0 < FStar.Seq.Base.length s /\ FStar.Seq.Properties.head s == x)).
;           (* - Could not prove post-condition *) FStar.Seq.Base.length s > 0)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       0 < FStar.Seq.Base.length s /\ FStar.Seq.Properties.head s == x /\
;       (forall (pure_result: Prims.unit).
;           FStar.Seq.Base.equal s (FStar.Seq.Base.cons x (FStar.Seq.Properties.tail s)) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let seq_helper_2’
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
       (HasType @x0 (Tm_type uu___194))
       (HasType @x1 (FStar.Seq.Base.seq uu___194 @x0))
       (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,20-20,36); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
        (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length uu___194 @x0 @x1)))
        ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(20,49-20,50)
        (or
         label_1
         ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
         (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___194 @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
           (=
            (Prims.l_and
             (Prims.b2t (Prims.op_LessThan (BoxInt 0) (FStar.Seq.Base.length uu___194 @x0 @x1)))
             (Prims.eq2 uu___194 @x0 (FStar.Seq.Properties.head uu___194 @x0 @x1) @x2))
            @x3))
          ;; def=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
          (and
           (implies
            ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,20-20,36); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
            (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length uu___194 @x0 @x1)))
            ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(20,49-20,50)
            (or
             label_2
             ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
             (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___194 @x0 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (Tm_refine_7b454e094049e602800b115bcaf59b2d uu___194 @x0 @x1 @x2))
              ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(21,54-21,55)
              (or
               label_3
               ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
               (>
                (BoxInt_proj_0 (FStar.Seq.Base.length uu___194 @x0 @x1))
                (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,20-20,36); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
           (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length uu___194 @x0 @x1)))
           ;; def=Pulse.Lib.Sort.Merge.Common.fst(20,40-20,55); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
           (= (FStar.Seq.Properties.head uu___194 @x0 @x1) @x2)
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_4 (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Sort.Merge.Common.fst(21,19-21,56); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
               (or
                label_5
                ;; def=Pulse.Lib.Sort.Merge.Common.fst(21,19-21,56); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
                (Valid
                 ;; def=Pulse.Lib.Sort.Merge.Common.fst(21,19-21,56); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
                 (FStar.Seq.Base.equal
                  uu___194
                  @x0
                  @x1
                  (FStar.Seq.Base.cons uu___194 @x0 @x2 (FStar.Seq.Properties.tail uu___194 @x0 @x1))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Sort.Merge.Common.fst(21,60-21,62)
                (ApplyTT @x3 @x4)))
             :qid @query.4)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x3 @x4)))
            :qid @query.5)))
         :qid @query.3))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.seq_helper_2, 1)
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
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
; _: t1 -> _: t2 -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_9c38d6c7dab0374b09744db8439b1708 (Term Term) Term)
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
; interpretation_Tm_arrow_9c38d6c7dab0374b09744db8439b1708
;;; Fact-ids: Name Pulse.Lib.SeqMatch.seq_seq_match_length; Namespace Pulse.Lib.SeqMatch
(assert
 (! ;; def=Pulse.Lib.SeqMatch.fsti(146,4-147,24); use=Pulse.Lib.SeqMatch.fsti(147,6-147,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x1 @x2))
     (and
      ;; def=Pulse.Lib.SeqMatch.fsti(146,4-147,24); use=Pulse.Lib.SeqMatch.fsti(147,6-147,24)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.SeqMatch_interpretation_Tm_arrow_9c38d6c7dab0374b09744db8439b1708.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.SeqMatch.fsti(146,4-147,24); use=Pulse.Lib.SeqMatch.fsti(147,6-147,24)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.SeqMatch_interpretation_Tm_arrow_9c38d6c7dab0374b09744db8439b1708.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x1 @x2)))
    :qid Pulse.Lib.SeqMatch_interpretation_Tm_arrow_9c38d6c7dab0374b09744db8439b1708))
  :named Pulse.Lib.SeqMatch_interpretation_Tm_arrow_9c38d6c7dab0374b09744db8439b1708))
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
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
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
; kinding_Tm_arrow_9c38d6c7dab0374b09744db8439b1708
;;; Fact-ids: Name Pulse.Lib.SeqMatch.seq_seq_match_length; Namespace Pulse.Lib.SeqMatch
(assert
 (! ;; def=Pulse.Lib.SeqMatch.fsti(146,4-147,24); use=Pulse.Lib.SeqMatch.fsti(147,6-147,24)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_9c38d6c7dab0374b09744db8439b1708))
  :named kinding_Tm_arrow_9c38d6c7dab0374b09744db8439b1708))
; Lemma: Pulse.Lib.SeqMatch.list_cons_precedes
;;; Fact-ids: Name Pulse.Lib.SeqMatch.list_cons_precedes; Namespace Pulse.Lib.SeqMatch
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (Prims.list @u0 @x1)))
     ;; def=Pulse.Lib.SeqMatch.fsti(68,2-68,34); use=Pulse.Lib.SeqMatch.fsti(68,2-68,34)
     (and
      ;; def=Pulse.Lib.SeqMatch.fsti(68,3-68,16); use=Pulse.Lib.SeqMatch.fsti(68,3-68,16)
      (Valid
       ;; def=Pulse.Lib.SeqMatch.fsti(68,3-68,16); use=Pulse.Lib.SeqMatch.fsti(68,3-68,16)
       (Prims.precedes @u0 @u0 @x1 (Prims.list @u0 @x1) @x2 (Prims.Cons @u0 @x1 @x2 @x3)))
      ;; def=Pulse.Lib.SeqMatch.fsti(68,20-68,33); use=Pulse.Lib.SeqMatch.fsti(68,20-68,33)
      (Valid
       ;; def=Pulse.Lib.SeqMatch.fsti(68,20-68,33); use=Pulse.Lib.SeqMatch.fsti(68,20-68,33)
       (Prims.precedes
        @u0
        @u0
        (Prims.list @u0 @x1)
        (Prims.list @u0 @x1)
        @x3
        (Prims.Cons @u0 @x1 @x2 @x3)))))
    :pattern ((Prims.Cons @u0 @x1 @x2 @x3))
    :qid lemma_Pulse.Lib.SeqMatch.list_cons_precedes))
  :named lemma_Pulse.Lib.SeqMatch.list_cons_precedes))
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
(declare-fun label_1 () Bool)

; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x1: tl).
;   Cons? v1 /\ FStar.Seq.Base.length c1 > 0 ==> 0 < FStar.Seq.Base.length c1
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12)
       (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x6))
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19)
       (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Sort.Merge.Common.fst(37,14-37,19)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Sort.Merge.Common.fst(37,14-37,19)
       (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x1: tl)
;   (sq: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0 /\ x1 == FStar.Seq.Base.index c1 0))
;   (__: Prims.unit).
;   Cons? v1 /\ FStar.Seq.Base.length c1 > 0
; Context: While encoding a query
; @Pulse.Lib.Sort.Merge.Common.fst(43,2-45,13): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1] (...)’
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
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x6 @x0 @x5 @x9))
       (HasType @x11 Prims.unit))
      ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(43,91-44,31)
      (and
       ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(43,91-43,93)
       (or
        label_1
        ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(43,91-43,93)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x6)))
       ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(44,27-44,31)
       (or
        label_2
        ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(44,27-44,31)
        (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)) (BoxInt_proj_0 (BoxInt 0))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x1: tl)
;   (sq: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0 /\ x1 == FStar.Seq.Base.index c1 0)).
;   Cons? v1 \/ FStar.Seq.Base.length c1 > 0
; Context: While encoding a query
; @Pulse.Lib.Sort.Merge.Common.fst(53,10-53,43): core_check_term_at_type
; @Pulse.Lib.Sort.Merge.Common.fst(53,10-53,56): st
; @Pulse.Lib.Sort.Merge.Common.fst(53,10-53,56): Tm_ST
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): check_tot_bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_TotBind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1] (...)’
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
      (@x9 Term)
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x6 @x0 @x5 @x9)))
      ;; def=Pulse.Lib.SeqMatch.Util.fsti(49,16-49,43); use=Pulse.Lib.Sort.Merge.Common.fst(53,13-53,43)
      (or
       label_1
       ;; def=Pulse.Lib.SeqMatch.Util.fsti(49,16-49,23); use=Pulse.Lib.Sort.Merge.Common.fst(53,13-53,43)
       (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x6))
       ;; def=Pulse.Lib.SeqMatch.Util.fsti(49,41-49,41); use=Pulse.Lib.Sort.Merge.Common.fst(53,13-53,43)
       (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_67b9c8bfa3d2d882a614ce497374e906 (Term Term Term Term) Term)
; haseq for Tm_refine_67b9c8bfa3d2d882a614ce497374e906
;;; Fact-ids: Name Pulse.Lib.SeqMatch.seq_list_match_cons_elim; Namespace Pulse.Lib.SeqMatch
(assert
 (! ;; def=Pulse.Lib.SeqMatch.fsti(89,20-89,49); use=Pulse.Lib.SeqMatch.fsti(89,20-89,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_67b9c8bfa3d2d882a614ce497374e906))
  :named haseqTm_refine_67b9c8bfa3d2d882a614ce497374e906))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.SeqMatch.seq_list_match_cons_elim; Namespace Pulse.Lib.SeqMatch
(assert
 (! ;; def=Pulse.Lib.SeqMatch.fsti(89,20-89,49); use=Pulse.Lib.SeqMatch.fsti(89,20-89,49)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.SeqMatch.fsti(89,21-89,28); use=Pulse.Lib.SeqMatch.fsti(89,21-89,28)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.SeqMatch.fsti(89,32-89,48); use=Pulse.Lib.SeqMatch.fsti(89,32-89,48)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_67b9c8bfa3d2d882a614ce497374e906))
  :named refinement_interpretation_Tm_refine_67b9c8bfa3d2d882a614ce497374e906))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.SeqMatch.seq_list_match_cons_elim; Namespace Pulse.Lib.SeqMatch
(assert
 (! ;; def=Pulse.Lib.SeqMatch.fsti(89,20-89,49); use=Pulse.Lib.SeqMatch.fsti(89,20-89,49)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_67b9c8bfa3d2d882a614ce497374e906))
  :named refinement_kinding_Tm_refine_67b9c8bfa3d2d882a614ce497374e906))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))

; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x1: tl)
;   (sq: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0 /\ x1 == FStar.Seq.Base.index c1 0))
;   (__: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0)).
;   FStar.Seq.Base.length c1 > 0 /\ Cons? v1
; Context: While encoding a query
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-54,26): core_check_term_at_type
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-56,32): st
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-56,32): Tm_ST
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): check_tot_bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_TotBind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1] (...)’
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
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x6 @x0 @x5 @x9))
       (HasType @x11 (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x1 @x6 @x0 @x5)))
      ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(55,17-55,38)
      (and
       ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(55,17-55,21)
       (or
        label_1
        ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=Pulse.Lib.Sort.Merge.Common.fst(55,17-55,21)
        (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(55,36-55,38)
       (or
        label_2
        ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(55,36-55,38)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x6)))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
; Equation for FStar.List.Tot.Base.hd
;;; Fact-ids: Name FStar.List.Tot.Base.hd; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(39,4-39,6); use=FStar.List.Tot.Base.fst(39,4-39,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.hd @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Cons @lb3) (Prims.Cons_@hd @lb3) Tm_unit)))
    :pattern ((FStar.List.Tot.Base.hd @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.hd))
  :named equation_FStar.List.Tot.Base.hd))
; haseq for Tm_refine_f360832bc8ab26c0c0b0547e2b675640
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1))))
    :qid haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named haseqTm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement_interpretation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_interpretation_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.hd; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(39,4-39,6); use=FStar.List.Tot.Base.fst(39,4-39,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.hd @u0 @x1 @x2) @x1))
    :pattern ((FStar.List.Tot.Base.hd @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.hd))
  :named typing_FStar.List.Tot.Base.hd))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))

; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x1: tl)
;   (sq: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0 /\ x1 == FStar.Seq.Base.index c1 0))
;   (__: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0)).
;   vmatch (FStar.Seq.Properties.head c1) (FStar.List.Tot.Base.hd v1) ==
;   vmatch x1 (FStar.List.Tot.Base.hd v1)
; Context: While encoding a query
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-56,32): st
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-56,32): Tm_ST
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(54,2-87,84): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): check_tot_bind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_TotBind
; @Pulse.Lib.Sort.Merge.Common.fst(52,1-87,84): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1] (...)’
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
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x6 @x0 @x5 @x9))
       (HasType @x11 (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x1 @x6 @x0 @x5)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(55,5-56,11); use=Pulse.Lib.Sort.Merge.Common.fst(54,8-54,26)
      (or
       label_1
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(55,5-56,11); use=Pulse.Lib.Sort.Merge.Common.fst(54,8-54,26)
       (=
        (ApplyTT
         (ApplyTT @x2 (FStar.Seq.Properties.head U_zero @x0 @x5))
         (FStar.List.Tot.Base.hd U_zero @x1 @x6))
        (ApplyTT (ApplyTT @x2 @x9) (FStar.List.Tot.Base.hd U_zero @x1 @x6)))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.GhostSet.empty (Universe Term) Term)
(declare-fun FStar.GhostSet.set (Universe Term) Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.iname () Term)
(declare-fun Pulse.Lib.Core.inames () Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Core.slprop_equivs (Term) Term)
(declare-fun Pulse.Lib.SeqMatch.seq_list_match (Universe Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Trade.trade (Term Term Term) Term)
; _: t -> v': t'{v' << v} -> Pulse.Lib.Core.slprop
(declare-fun Tm_arrow_862304d9e24d41ecc820b3ff29ed147b (Term Universe Term Term Universe) Term)
(declare-fun Tm_refine_556b4cb22878ea0327548dbe495c44ac (Universe Term Term) Term)
; interpretation_Tm_arrow_862304d9e24d41ecc820b3ff29ed147b
;;; Fact-ids: Name Pulse.Lib.SeqMatch.seq_list_match; Namespace Pulse.Lib.SeqMatch
(assert
 (! ;; def=Pulse.Lib.SeqMatch.fsti(32,4-35,51); use=Pulse.Lib.SeqMatch.fsti(35,16-35,51)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@u5 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_862304d9e24d41ecc820b3ff29ed147b @x1 @u2 @x3 @x4 @u5))
     (and
      ;; def=Pulse.Lib.SeqMatch.fsti(32,4-35,51); use=Pulse.Lib.SeqMatch.fsti(35,16-35,51)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 @x1)
          (HasType @x7 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid Pulse.Lib.SeqMatch_interpretation_Tm_arrow_862304d9e24d41ecc820b3ff29ed147b.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.SeqMatch.fsti(32,4-35,51); use=Pulse.Lib.SeqMatch.fsti(35,16-35,51)
      (forall ((@x6 Term))
       (! (implies (HasType @x6 @x1) (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid Pulse.Lib.SeqMatch_interpretation_Tm_arrow_862304d9e24d41ecc820b3ff29ed147b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_862304d9e24d41ecc820b3ff29ed147b @x1 @u2 @x3 @x4 @u5)))
    :qid Pulse.Lib.SeqMatch_interpretation_Tm_arrow_862304d9e24d41ecc820b3ff29ed147b))
  :named Pulse.Lib.SeqMatch_interpretation_Tm_arrow_862304d9e24d41ecc820b3ff29ed147b))
; Equation for FStar.List.Tot.Base.tail
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.tail @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Cons @lb3) (Prims.Cons_@tl @lb3) Tm_unit)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tail))
  :named equation_FStar.List.Tot.Base.tail))
; Equation for FStar.List.Tot.Base.tl
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.List.Tot.Base.tl @u0 @x1 @x2) (FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tl))
  :named equation_FStar.List.Tot.Base.tl))
; Equation for Pulse.Lib.Core.emp_inames
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
     (Pulse.Lib.Core.emp_inames @u0)
     (FStar.GhostSet.empty U_zero Pulse.Lib.Core.iname))
    :pattern
     (;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
      (Pulse.Lib.Core.emp_inames @u0))
    :qid equation_Pulse.Lib.Core.emp_inames))
  :named equation_Pulse.Lib.Core.emp_inames))
; Equation for Pulse.Lib.Core.inames
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (= Pulse.Lib.Core.inames (FStar.GhostSet.set U_zero Pulse.Lib.Core.iname))
  :named equation_Pulse.Lib.Core.inames))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.iname))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.inames))
; haseq for Tm_refine_556b4cb22878ea0327548dbe495c44ac
;;; Fact-ids: Name FStar.Order.compare_list; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2))))
    :qid haseqTm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named haseqTm_refine_556b4cb22878ea0327548dbe495c44ac))
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_star))
  :named lemma_Pulse.Lib.Core.timeless_star))
; refinement_interpretation
;;; Fact-ids: Name FStar.Order.compare_list; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
      (Valid
       ;; def=FStar.Order.fst(72,10-72,17); use=FStar.Order.fst(72,10-72,17)
       (Prims.precedes @u2 @u2 @x3 (Prims.list @u2 @x3) @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named refinement_interpretation_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
; refinement kinding
;;; Fact-ids: Name FStar.Order.compare_list; Namespace FStar.Order
(assert
 (! ;; def=FStar.Order.fst(72,6-72,18); use=FStar.Order.fst(72,6-72,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_556b4cb22878ea0327548dbe495c44ac @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
  :named refinement_kinding_Tm_refine_556b4cb22878ea0327548dbe495c44ac))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.empty; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(30,4-30,9); use=FStar.GhostSet.fsti(30,4-30,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.GhostSet.empty @u0 @x1) (FStar.GhostSet.set @u0 @x1)))
    :pattern ((FStar.GhostSet.empty @u0 @x1))
    :qid typing_FStar.GhostSet.empty))
  :named typing_FStar.GhostSet.empty))
; free var typing
;;; Fact-ids: Name FStar.GhostSet.set; Namespace FStar.GhostSet
(assert
 (! ;; def=FStar.GhostSet.fsti(21,4-21,7); use=FStar.GhostSet.fsti(21,4-21,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.GhostSet.set @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.GhostSet.set @u0 @x1))
    :qid typing_FStar.GhostSet.set))
  :named typing_FStar.GhostSet.set))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tail @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tail))
  :named typing_FStar.List.Tot.Base.tail))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tl))
  :named typing_FStar.List.Tot.Base.tl))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp_inames; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(182,4-182,14); use=Pulse.Lib.Core.fsti(182,4-182,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp_inames @u0) Pulse.Lib.Core.inames)
    :pattern ((Pulse.Lib.Core.emp_inames @u0))
    :qid typing_Pulse.Lib.Core.emp_inames))
  :named typing_Pulse.Lib.Core.emp_inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.iname; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.iname (Tm_type U_zero)) :named typing_Pulse.Lib.Core.iname))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.inames; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.inames (Tm_type U_zero)) :named typing_Pulse.Lib.Core.inames))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(87,6-87,8); use=Pulse.Lib.Core.fsti(87,6-87,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SeqMatch.seq_list_match; Namespace Pulse.Lib.SeqMatch
(assert
 (! ;; def=Pulse.Lib.SeqMatch.fsti(31,4-31,18); use=Pulse.Lib.SeqMatch.fsti(31,4-31,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x2))
      (HasType @x5 (Prims.list @u1 @x3))
      (HasType @x6 (Tm_arrow_862304d9e24d41ecc820b3ff29ed147b @x2 @u1 @x3 @x5 @u0)))
     (HasType (Pulse.Lib.SeqMatch.seq_list_match @u0 @u1 @x2 @x3 @x4 @x5 @x6) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.SeqMatch.seq_list_match @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Lib.SeqMatch.seq_list_match))
  :named typing_Pulse.Lib.SeqMatch.seq_list_match))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Trade.trade; Namespace Pulse.Lib.Trade
(assert
 (! ;; def=Pulse.Lib.Trade.fsti(29,4-29,9); use=Pulse.Lib.Trade.fsti(29,4-29,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.inames)
      (HasType @x1 Pulse.Lib.Core.slprop)
      (HasType @x2 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Trade.trade @x0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Trade.trade @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Trade.trade))
  :named typing_Pulse.Lib.Trade.trade))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))

(declare-fun Tm_refine_97b18575e3e2f561c8529578c86b8719 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_97b18575e3e2f561c8529578c86b8719 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(158,2-162,3); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(159,6-159,52); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Pulse.Lib.Core.slprop)
          (HasType @x3 Pulse.Lib.Core.slprop)
          (HasType @x4 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
         (=
          (Pulse.Lib.Core.op_Star_Star @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4))
          (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x2 @x3) @x4)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.1))
      ;; def=Pulse.Lib.Core.fsti(160,6-160,36); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Pulse.Lib.Core.slprop) (HasType @x3 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
         (= (Pulse.Lib.Core.op_Star_Star @x2 @x3) (Pulse.Lib.Core.op_Star_Star @x3 @x2)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.2))
      ;; def=Pulse.Lib.Core.fsti(161,6-161,31); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.slprop)
         ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
         (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x2) @x2))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.3))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719))
    :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
  :named refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; haseq for Tm_refine_97b18575e3e2f561c8529578c86b8719
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_97b18575e3e2f561c8529578c86b8719))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_97b18575e3e2f561c8529578c86b8719))
(declare-fun Tm_refine_fc45601ef22037f0b968211273c9c7a3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
      (= @x2 (Pulse.Lib.Core.slprop_equivs Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2)))
    :qid refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; haseq for Tm_refine_fc45601ef22037f0b968211273c9c7a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0))))
    :qid haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x1: tl)
;   (sq: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0 /\ x1 == FStar.Seq.Base.index c1 0))
;   (__: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   _:
;   Prims.unit
;     { (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;           p ** q ** r == (p ** q) ** r) /\
;       (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;       (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) })
;   (__: Prims.squash (__ == Pulse.Lib.Core.slprop_equivs ())).
;   Pulse.Lib.Trade.trade (Pulse.Lib.SeqMatch.seq_list_match c accu vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match seq![x1] [FStar.List.Tot.Base.hd v1] vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match (FStar.Seq.Properties.tail c1)
;         (FStar.List.Tot.Base.tl v1)
;         vmatch)
;     (Pulse.Lib.SeqMatch.seq_list_match c accu vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match c1 v1 vmatch) ==
;   Pulse.Lib.Trade.trade ((Pulse.Lib.SeqMatch.seq_list_match c accu vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match seq![x1] [FStar.List.Tot.Base.hd v1] vmatch) **
;       Pulse.Lib.SeqMatch.seq_list_match (FStar.Seq.Properties.tail c1)
;         (FStar.List.Tot.Base.tl v1)
;         vmatch)
;     (Pulse.Lib.SeqMatch.seq_list_match c accu vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match c1 v1 vmatch)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1] (...)’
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
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term)
      (@x16 Term)
      (@x17 Term)
      (@x18 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x6 @x0 @x5 @x9))
       (HasType @x11 (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x1 @x6 @x0 @x5))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit)
       (HasType @x16 Prims.unit)
       (HasType @x17 Tm_refine_97b18575e3e2f561c8529578c86b8719)
       (HasType @x18 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x17)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(62,11-67,22); use=Pulse.Lib.Sort.Merge.Common.fst(62,11-67,22)
      (or
       label_1
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(62,11-67,22); use=Pulse.Lib.Sort.Merge.Common.fst(62,11-67,22)
       (=
        (Pulse.Lib.Trade.trade
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x3 @x4 @x2)
          (Pulse.Lib.Core.op_Star_Star
           (Pulse.Lib.SeqMatch.seq_list_match
            U_zero
            U_zero
            @x0
            @x1
            (FStar.Seq.Base.cons U_zero @x0 @x9 (FStar.Seq.Base.empty U_zero @x0))
            (Prims.Cons U_zero @x1 (FStar.List.Tot.Base.hd U_zero @x1 @x6) (Prims.Nil U_zero @x1))
            @x2)
           (Pulse.Lib.SeqMatch.seq_list_match
            U_zero
            U_zero
            @x0
            @x1
            (FStar.Seq.Properties.tail U_zero @x0 @x5)
            (FStar.List.Tot.Base.tl U_zero @x1 @x6)
            @x2)))
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x3 @x4 @x2)
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x5 @x6 @x2)))
        (Pulse.Lib.Trade.trade
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.Core.op_Star_Star
           (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x3 @x4 @x2)
           (Pulse.Lib.SeqMatch.seq_list_match
            U_zero
            U_zero
            @x0
            @x1
            (FStar.Seq.Base.cons U_zero @x0 @x9 (FStar.Seq.Base.empty U_zero @x0))
            (Prims.Cons U_zero @x1 (FStar.List.Tot.Base.hd U_zero @x1 @x6) (Prims.Nil U_zero @x1))
            @x2))
          (Pulse.Lib.SeqMatch.seq_list_match
           U_zero
           U_zero
           @x0
           @x1
           (FStar.Seq.Properties.tail U_zero @x0 @x5)
           (FStar.List.Tot.Base.tl U_zero @x1 @x6)
           @x2))
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x3 @x4 @x2)
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x5 @x6 @x2))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1, 6)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.append.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.append
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (Prims.Cons
          @u1
          @x2
          (Prims.Cons_@hd @lb5)
          (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
; Lemma: FStar.List.Tot.Properties.precedes_append_cons_r
;;; Fact-ids: Name FStar.List.Tot.Properties.precedes_append_cons_r; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
     (Valid
      ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
      (Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4)))))
    :pattern
     ((Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4))))
    :qid lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
  :named lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.append))
  :named typing_FStar.List.Tot.Base.append))
(push) ;; push{1
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))

(declare-fun Tm_refine_97b18575e3e2f561c8529578c86b8719 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_97b18575e3e2f561c8529578c86b8719 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.fsti(158,2-162,3); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719)
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.fsti(159,6-159,52); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 Pulse.Lib.Core.slprop)
          (HasType @x3 Pulse.Lib.Core.slprop)
          (HasType @x4 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(159,21-159,51); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
         (=
          (Pulse.Lib.Core.op_Star_Star @x2 (Pulse.Lib.Core.op_Star_Star @x3 @x4))
          (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.op_Star_Star @x2 @x3) @x4)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.1))
      ;; def=Pulse.Lib.Core.fsti(160,6-160,36); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 Pulse.Lib.Core.slprop) (HasType @x3 Pulse.Lib.Core.slprop))
         ;; def=Pulse.Lib.Core.fsti(160,19-160,35); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
         (= (Pulse.Lib.Core.op_Star_Star @x2 @x3) (Pulse.Lib.Core.op_Star_Star @x3 @x2)))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.2))
      ;; def=Pulse.Lib.Core.fsti(161,6-161,31); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 Pulse.Lib.Core.slprop)
         ;; def=Pulse.Lib.Core.fsti(161,17-161,30); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,15)
         (= (Pulse.Lib.Core.op_Star_Star (Pulse.Lib.Core.emp Dummy_value) @x2) @x2))
        :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719.3))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_97b18575e3e2f561c8529578c86b8719))
    :qid refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
  :named refinement_interpretation_Tm_refine_97b18575e3e2f561c8529578c86b8719))
; haseq for Tm_refine_97b18575e3e2f561c8529578c86b8719
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_97b18575e3e2f561c8529578c86b8719))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_97b18575e3e2f561c8529578c86b8719))
(declare-fun Tm_refine_fc45601ef22037f0b968211273c9c7a3 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_kinding_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
      (= @x2 (Pulse.Lib.Core.slprop_equivs Tm_unit))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x2)))
    :qid refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named refinement_interpretation_Tm_refine_fc45601ef22037f0b968211273c9c7a3))
; haseq for Tm_refine_fc45601ef22037f0b968211273c9c7a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(61,16-61,18); use=Pulse.Lib.Sort.Merge.Common.fst(61,2-61,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x0))))
    :qid haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))
  :named haseqTm_refine_fc45601ef22037f0b968211273c9c7a3))


; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x1: tl)
;   (sq: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0 /\ x1 == FStar.Seq.Base.index c1 0))
;   (__: Prims.squash (Cons? v1 /\ FStar.Seq.Base.length c1 > 0)) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit) (__: Prims.unit)
;   (__:
;   _:
;   Prims.unit
;     { (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;           p ** q ** r == (p ** q) ** r) /\
;       (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;       (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) })
;   (__: Prims.squash (__ == Pulse.Lib.Core.slprop_equivs ())) (__: Prims.unit) (__: Prims.unit)
;   (__: Prims.unit) (__: Prims.unit)
;   (__:
;   _:
;   Prims.unit
;     { (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop) (r: Pulse.Lib.Core.slprop).
;           p ** q ** r == (p ** q) ** r) /\
;       (forall (p: Pulse.Lib.Core.slprop) (q: Pulse.Lib.Core.slprop). p ** q == q ** p) /\
;       (forall (p: Pulse.Lib.Core.slprop). Pulse.Lib.Core.emp ** p == p) })
;   (__: Prims.squash (__ == Pulse.Lib.Core.slprop_equivs ())).
;   Pulse.Lib.Trade.trade ((Pulse.Lib.SeqMatch.seq_list_match (FStar.Seq.Base.append c seq![x1])
;         (accu @ [FStar.List.Tot.Base.hd v1])
;         vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match (FStar.Seq.Properties.tail c1)
;         (FStar.List.Tot.Base.tl v1)
;         vmatch) **
;       Pulse.Lib.SeqMatch.seq_list_match c2 v2 vmatch)
;     ((Pulse.Lib.SeqMatch.seq_list_match c accu vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match c1 v1 vmatch) **
;       Pulse.Lib.SeqMatch.seq_list_match c2 v2 vmatch) ==
;   Pulse.Lib.Trade.trade (Pulse.Lib.SeqMatch.seq_list_match (FStar.Seq.Base.append c seq![x1])
;         (accu @ [FStar.List.Tot.Base.hd v1])
;         vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match (FStar.Seq.Properties.tail c1)
;         (FStar.List.Tot.Base.tl v1)
;         vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match c2 v2 vmatch)
;     (Pulse.Lib.SeqMatch.seq_list_match c accu vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match c1 v1 vmatch **
;       Pulse.Lib.SeqMatch.seq_list_match c2 v2 vmatch)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1] (...)’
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
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term)
      (@x13 Term)
      (@x14 Term)
      (@x15 Term)
      (@x16 Term)
      (@x17 Term)
      (@x18 Term)
      (@x19 Term)
      (@x20 Term)
      (@x21 Term)
      (@x22 Term)
      (@x23 Term)
      (@x24 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x6 @x0 @x5 @x9))
       (HasType @x11 (Tm_refine_67b9c8bfa3d2d882a614ce497374e906 @x1 @x6 @x0 @x5))
       (HasType @x12 Prims.unit)
       (HasType @x13 Prims.unit)
       (HasType @x14 Prims.unit)
       (HasType @x15 Prims.unit)
       (HasType @x16 Prims.unit)
       (HasType @x17 Tm_refine_97b18575e3e2f561c8529578c86b8719)
       (HasType @x18 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x17))
       (HasType @x19 Prims.unit)
       (HasType @x20 Prims.unit)
       (HasType @x21 Prims.unit)
       (HasType @x22 Prims.unit)
       (HasType @x23 Tm_refine_97b18575e3e2f561c8529578c86b8719)
       (HasType @x24 (Tm_refine_fc45601ef22037f0b968211273c9c7a3 @x23)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(76,11-82,22); use=Pulse.Lib.Sort.Merge.Common.fst(76,11-82,22)
      (or
       label_1
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(76,11-82,22); use=Pulse.Lib.Sort.Merge.Common.fst(76,11-82,22)
       (=
        (Pulse.Lib.Trade.trade
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.Core.op_Star_Star
           (Pulse.Lib.SeqMatch.seq_list_match
            U_zero
            U_zero
            @x0
            @x1
            (FStar.Seq.Base.append
             U_zero
             @x0
             @x3
             (FStar.Seq.Base.cons U_zero @x0 @x9 (FStar.Seq.Base.empty U_zero @x0)))
            (FStar.List.Tot.Base.append
             U_zero
             @x1
             @x4
             (Prims.Cons U_zero @x1 (FStar.List.Tot.Base.hd U_zero @x1 @x6) (Prims.Nil U_zero @x1)))
            @x2)
           (Pulse.Lib.SeqMatch.seq_list_match
            U_zero
            U_zero
            @x0
            @x1
            (FStar.Seq.Properties.tail U_zero @x0 @x5)
            (FStar.List.Tot.Base.tl U_zero @x1 @x6)
            @x2))
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x7 @x8 @x2))
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.Core.op_Star_Star
           (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x3 @x4 @x2)
           (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x5 @x6 @x2))
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x7 @x8 @x2)))
        (Pulse.Lib.Trade.trade
         (Pulse.Lib.Core.emp_inames Dummy_value)
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.SeqMatch.seq_list_match
           U_zero
           U_zero
           @x0
           @x1
           (FStar.Seq.Base.append
            U_zero
            @x0
            @x3
            (FStar.Seq.Base.cons U_zero @x0 @x9 (FStar.Seq.Base.empty U_zero @x0)))
           (FStar.List.Tot.Base.append
            U_zero
            @x1
            @x4
            (Prims.Cons U_zero @x1 (FStar.List.Tot.Base.hd U_zero @x1 @x6) (Prims.Nil U_zero @x1)))
           @x2)
          (Pulse.Lib.Core.op_Star_Star
           (Pulse.Lib.SeqMatch.seq_list_match
            U_zero
            U_zero
            @x0
            @x1
            (FStar.Seq.Properties.tail U_zero @x0 @x5)
            (FStar.List.Tot.Base.tl U_zero @x1 @x6)
            @x2)
           (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x7 @x8 @x2)))
         (Pulse.Lib.Core.op_Star_Star
          (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x3 @x4 @x2)
          (Pulse.Lib.Core.op_Star_Star
           (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x5 @x6 @x2)
           (Pulse.Lib.SeqMatch.seq_list_match U_zero U_zero @x0 @x1 @x7 @x8 @x2)))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_1, 7)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x2: tl).
;   Cons? v2 /\ FStar.Seq.Base.length c2 > 0 ==> 0 < FStar.Seq.Base.length c2
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2] (...)’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12); use=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12)
       (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x8))
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19); use=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19)
       (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x7)) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Sort.Merge.Common.fst(115,14-115,19)
      (or
       label_1
       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Sort.Merge.Common.fst(115,14-115,19)
       (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x7)))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12); use=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19); use=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(115,7-115,9); use=Pulse.Lib.Sort.Merge.Common.fst(115,7-115,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x2: tl)
;   (sq: Prims.squash (Cons? v2 /\ FStar.Seq.Base.length c2 > 0 /\ x2 == FStar.Seq.Base.index c2 0))
;   (__: Prims.unit).
;   Cons? v2 /\ FStar.Seq.Base.length c2 > 0
; Context: While encoding a query
; @Pulse.Lib.Sort.Merge.Common.fst(121,2-123,13): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2] (...)’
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
      (@x9 Term)
      (@x10 Term)
      (@x11 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x8 @x0 @x7 @x9))
       (HasType @x11 Prims.unit))
      ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(121,91-122,67)
      (and
       ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(121,91-121,93)
       (or
        label_1
        ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(121,91-121,93)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x8)))
       ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(122,63-122,67)
       (or
        label_2
        ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(122,63-122,67)
        (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x7)) (BoxInt_proj_0 (BoxInt 0))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12); use=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19); use=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(115,7-115,9); use=Pulse.Lib.Sort.Merge.Common.fst(115,7-115,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x2: tl)
;   (sq: Prims.squash (Cons? v2 /\ FStar.Seq.Base.length c2 > 0 /\ x2 == FStar.Seq.Base.index c2 0)).
;   Cons? v2 /\ FStar.Seq.Base.length c2 > 0 /\ x2 == FStar.Seq.Base.index c2 0
; Context: While encoding a query
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21): core_check_term_at_type
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-140,6): st
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-140,6): Tm_ST
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2] (...)’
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
      (@x9 Term)
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x8 @x0 @x7 @x9)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(34,14-38,3); use=Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21)
      (and
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21)
       (or
        label_1
        ;; def=Pulse.Lib.Sort.Merge.Common.fst(35,4-35,12); use=Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x8)))
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21)
       (or
        label_2
        ;; def=Pulse.Lib.Sort.Merge.Common.fst(36,19-36,19); use=Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21)
        (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x7)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21)
       (or
        label_3
        ;; def=Pulse.Lib.Sort.Merge.Common.fst(37,7-37,9); use=Pulse.Lib.Sort.Merge.Common.fst(131,2-131,21)
        (= @x9 (FStar.Seq.Base.index U_zero @x0 @x7 (BoxInt 0))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_e42645933a9721a2966c7b02208f0f4e (Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_kinding_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12); use=Pulse.Lib.Sort.Merge.Common.fst(113,4-113,12)
      (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x2 @x3))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19); use=Pulse.Lib.Sort.Merge.Common.fst(114,19-114,19)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x4 @x5)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Sort.Merge.Common.fst(115,7-115,9); use=Pulse.Lib.Sort.Merge.Common.fst(115,7-115,9)
      (= @x6 (FStar.Seq.Base.index U_zero @x4 @x5 (BoxInt 0)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named refinement_interpretation_Tm_refine_e42645933a9721a2966c7b02208f0f4e))
; haseq for Tm_refine_e42645933a9721a2966c7b02208f0f4e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3); use=Pulse.Lib.Sort.Merge.Common.fst(112,14-116,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
  :named haseqTm_refine_e42645933a9721a2966c7b02208f0f4e))
; Encoding query formula : forall (tl: Type0) (th: Type0) (vmatch: (_: tl -> _: th -> Pulse.Lib.Core.slprop))
;   (c: FStar.Seq.Base.seq tl) (accu: Prims.list th) (c1: FStar.Seq.Base.seq tl) (v1: Prims.list th)
;   (c2: FStar.Seq.Base.seq tl) (v2: Prims.list th) (x2: tl)
;   (sq: Prims.squash (Cons? v2 /\ FStar.Seq.Base.length c2 > 0 /\ x2 == FStar.Seq.Base.index c2 0))
;   (__: Prims.unit) (__: Prims.unit).
;   Cons? v2 /\ FStar.Seq.Base.length c2 > 0
; Context: While encoding a query
; @Pulse.Lib.Sort.Merge.Common.fst(145,2-145,13): core_check_term_at_type
; @Pulse.Lib.Sort.Merge.Common.fst(145,2-148,5): st
; @Pulse.Lib.Sort.Merge.Common.fst(145,2-148,5): Tm_ST
; @Pulse.Lib.Sort.Merge.Common.fst(145,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(145,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(145,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(145,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(141,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(141,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(141,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(141,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): check_bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): Tm_Bind
; @Pulse.Lib.Sort.Merge.Common.fst(131,2-156,6): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2] (...)’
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
      (@x9 Term)
      (@x10 Term)
      (@x11 Term)
      (@x12 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (Tm_type U_zero))
       (HasType @x2 (Tm_arrow_9c38d6c7dab0374b09744db8439b1708 @x0 @x1))
       (HasType @x3 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x4 (Prims.list U_zero @x1))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 (Prims.list U_zero @x1))
       (HasType @x7 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x8 (Prims.list U_zero @x1))
       (HasType @x9 @x0)
       (HasType @x10 (Tm_refine_e42645933a9721a2966c7b02208f0f4e @x1 @x8 @x0 @x7 @x9))
       (HasType @x11 Prims.unit)
       (HasType @x12 Prims.unit))
      ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(46,94-47,34)
      (and
       ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(46,94-46,96)
       (or
        label_1
        ;; def=FStar.List.Tot.Base.fst(38,18-38,25); use=Pulse.Lib.Sort.Merge.Common.fst(46,94-46,96)
        (BoxBool_proj_0 (Prims.uu___is_Cons U_zero @x1 @x8)))
       ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(47,30-47,34)
       (or
        label_2
        ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=Pulse.Lib.Sort.Merge.Common.fst(47,30-47,34)
        (> (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x7)) (BoxInt_proj_0 (BoxInt 0))))))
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

; QUERY ID: (Pulse.Lib.Sort.Merge.Common.merge_aux_consume_2, 4)
; STATUS: unsat
