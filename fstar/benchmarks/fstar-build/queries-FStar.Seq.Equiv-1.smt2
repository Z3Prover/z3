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
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ (Universe Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity (Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv@tok (Universe) Term)
(declare-fun FStar.IntegerIntervals.interval (Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_condition (Term Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_type (Term Term) Term)
(declare-fun FStar.IntegerIntervals.under (Term) Term)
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
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Equiv.eq_of_seq (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Seq.Equiv.eq_of_seq.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.un_snoc (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq x x)
(declare-fun Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 (Term Term Universe) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (requires eq x y) (ensures eq y x)
(declare-fun Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd (Term Term Universe) Term)
; x: a -> y: a -> z: a -> FStar.Pervasives.Lemma (requires eq x y /\ eq y z) (ensures eq x z)
(declare-fun Tm_arrow_c50dacffbddc8b7e8983e24975dde472 (Term Term Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; projectee: equiv a -> _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_fab84e6afc892ca93c78ca3949230b64 (Universe) Term)
(declare-fun Tm_refine_08c147be678c982b4c352f75d8eec630 (Term Term Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5d9696350a157477e21b91be2606dfff (Universe Term) Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
(declare-fun Tm_refine_97ae7a69cd5f02d44d6644f169486ebb (Term Term) Term)
(declare-fun Tm_refine_9a97b1e6b8592dc7d674835070a48bbc (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b372a24d89856fd2323cc7a66e574377 (Universe Term Term) Term)
(declare-fun Tm_refine_b85d2a162d78f833de0a4223b666960d (Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 (Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.EQ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.EQ
    (FStar.Algebra.CommMonoid.Equiv.EQ_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry __@x0)
    (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity __@x0)))))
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Equiv.eq_of_seq.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
  :named @fuel_correspondence_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Seq.Equiv.eq_of_seq.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (FStar.Seq.Equiv.eq_of_seq.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((FStar.Seq.Equiv.eq_of_seq.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
  :named @kick_partial_app_0d8512a590581c5b0293a93bac1f5357))
; kick_partial_app
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_203df9465157e414b3a89dfa1f558e24))
  :named @kick_partial_app_203df9465157e414b3a89dfa1f558e24))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_plus_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b85d2a162d78f833de0a4223b666960d @x1 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
           (ApplyTT (ApplyTT @x1 @x5) @x6))
          (HasType @x4 @x2)
          (HasType @x5 @x2)
          (HasType @x6 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_08c147be678c982b4c352f75d8eec630 @x1 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x2) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x2) (HasType @x5 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x1 @x2 @u3)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623)
     (and
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.int) (HasType @x2 Prims.int))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.1))
      (IsTotFun @x0)
      ;; def=Prims.fst(508,13-508,34); use=Prims.fst(508,13-508,34)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.int) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
    :qid Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
  :named Prims_interpretation_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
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
; Assumption: FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
         (! (implies
           (and
            (HasType @x2 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
            (HasType @x3 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0))
            (HasType @x4 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0))
            (HasType @x5 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))
           (and
            (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x1 @x2 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x2 @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x2 @x1 @u0)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.equiv__uu___haseq))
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
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 119 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.EQ))
; Constructor distinct
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.equiv))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x7 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x7 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x7 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x7 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.EQ))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x2 @u1))
      (HasTypeFuel @u0 @x4 (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x2 @x3 @u1))
      (HasTypeFuel @u0 @x5 (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x3 @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x3 @x2 @u1)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.EQ@tok))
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
; Equation for FStar.IntegerIntervals.interval
;;; Fact-ids: Name FStar.IntegerIntervals.interval; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(38,5-38,13); use=FStar.IntegerIntervals.fst(38,5-38,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.interval @x0 @x1)
     (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1))
    :pattern ((FStar.IntegerIntervals.interval @x0 @x1))
    :qid equation_FStar.IntegerIntervals.interval))
  :named equation_FStar.IntegerIntervals.interval))
; Equation for FStar.IntegerIntervals.interval_condition
;;; Fact-ids: Name FStar.IntegerIntervals.interval_condition; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(33,4-33,22); use=FStar.IntegerIntervals.fst(33,4-33,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IntegerIntervals.interval_condition @x0 @x1 @x2)
     (Prims.op_AmpAmp (Prims.op_LessThanOrEqual @x0 @x2) (Prims.op_LessThan @x2 @x1)))
    :pattern ((FStar.IntegerIntervals.interval_condition @x0 @x1 @x2))
    :qid equation_FStar.IntegerIntervals.interval_condition))
  :named equation_FStar.IntegerIntervals.interval_condition))
; Equation for FStar.IntegerIntervals.interval_type
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,5-35,18); use=FStar.IntegerIntervals.fst(35,5-35,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.IntegerIntervals.interval_type @x0 @x1)
     (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1))
    :pattern ((FStar.IntegerIntervals.interval_type @x0 @x1))
    :qid equation_FStar.IntegerIntervals.interval_type))
  :named equation_FStar.IntegerIntervals.interval_type))
; Equation for FStar.IntegerIntervals.under
;;; Fact-ids: Name FStar.IntegerIntervals.under; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(47,5-47,10); use=FStar.IntegerIntervals.fst(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.IntegerIntervals.under @x0) (FStar.IntegerIntervals.interval (BoxInt 0) @x0))
    :pattern ((FStar.IntegerIntervals.under @x0))
    :qid equation_FStar.IntegerIntervals.under))
  :named equation_FStar.IntegerIntervals.under))
; Equation for FStar.Pervasives.Native.fst
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___1 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.fst))
  :named equation_FStar.Pervasives.Native.fst))
; Equation for FStar.Pervasives.Native.snd
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4)
     (FStar.Pervasives.Native.__proj__Mktuple2__item___2 @u0 @u1 @x2 @x3 @x4))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid equation_FStar.Pervasives.Native.snd))
  :named equation_FStar.Pervasives.Native.snd))
; Equation for FStar.Seq.Properties.snoc
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 @x2 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x3)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.snoc))
  :named equation_FStar.Seq.Properties.snoc))
; Equation for FStar.Seq.Properties.split
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u0
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) @x3)
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (FStar.Seq.Base.length @u0 @x1 @x2))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.split))
  :named equation_FStar.Seq.Properties.split))
; Equation for FStar.Seq.Properties.un_snoc
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
     (let
       ((@lb3
         (FStar.Seq.Properties.split
          @u0
          @x1
          @x2
          (Prims.op_Subtraction (FStar.Seq.Base.length @u0 @x1 @x2) (BoxInt 1)))))
      (FStar.Pervasives.Native.Mktuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (FStar.Seq.Base.index @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3) (BoxInt 0)))))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.un_snoc))
  :named equation_FStar.Seq.Properties.un_snoc))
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
; Equation for fuel-instrumented recursive function: FStar.Seq.Equiv.eq_of_seq
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasType @x4 (FStar.Seq.Base.seq @u1 @x2))
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x2)))
     (=
      (FStar.Seq.Equiv.eq_of_seq.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (Prims.l_and
       (Prims.b2t
        (Prims.op_Equality
         Prims.nat
         (FStar.Seq.Base.length @u1 @x2 @x4)
         (FStar.Seq.Base.length @u1 @x2 @x5)))
       (Prims.l_or
        (Prims.b2t (Prims.op_Equality Prims.int (FStar.Seq.Base.length @u1 @x2 @x4) (BoxInt 0)))
        (let ((@lb6 (FStar.Seq.Properties.un_snoc @u1 @x2 @x4)))
         (let ((@lb7 (FStar.Seq.Properties.un_snoc @u1 @x2 @x5)))
          (Prims.l_and
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))
            (FStar.Pervasives.Native.Mktuple2_@_2 @lb7))
           (FStar.Seq.Equiv.eq_of_seq.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)
            (FStar.Pervasives.Native.Mktuple2_@_1 @lb7)))))))))
    :weight 0
    :pattern ((FStar.Seq.Equiv.eq_of_seq.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
  :named equation_with_fuel_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.EQ @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.EQ_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.EQ_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.equiv @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.equiv))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0)
     (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Addition@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x1) @x2) (Prims.op_Addition @x1 @x2))
       :pattern ((Prims.op_Addition @x1 @x2))
       :qid function_token_typing_Prims.op_Addition.1)))
    :pattern ((ApplyTT @x0 Prims.op_Addition@tok))
    :qid function_token_typing_Prims.op_Addition))
  :named function_token_typing_Prims.op_Addition))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_08c147be678c982b4c352f75d8eec630
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3))))
    :qid haseqTm_refine_08c147be678c982b4c352f75d8eec630))
  :named haseqTm_refine_08c147be678c982b4c352f75d8eec630))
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
; haseq for Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1))))
    :qid haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named haseqTm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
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
; haseq for Tm_refine_5d9696350a157477e21b91be2606dfff
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1))))
    :qid haseqTm_refine_5d9696350a157477e21b91be2606dfff))
  :named haseqTm_refine_5d9696350a157477e21b91be2606dfff))
; haseq for Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2))))
    :qid haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named haseqTm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; haseq for Tm_refine_97ae7a69cd5f02d44d6644f169486ebb
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1))))
    :qid haseqTm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named haseqTm_refine_97ae7a69cd5f02d44d6644f169486ebb))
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
; haseq for Tm_refine_b372a24d89856fd2323cc7a66e574377
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (FStar.Seq.Base.seq @u0 @x2) @x2))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2))))
    :qid haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
  :named haseqTm_refine_b372a24d89856fd2323cc7a66e574377))
; haseq for Tm_refine_b85d2a162d78f833de0a4223b666960d
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2))))
    :qid haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
  :named haseqTm_refine_b85d2a162d78f833de0a4223b666960d))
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
; haseq for Tm_refine_fcf1a3596fffd49dd2e91f2678358f19
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1))))
    :qid haseqTm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named haseqTm_refine_fcf1a3596fffd49dd2e91f2678358f19))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok.1)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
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
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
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
; kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fab84e6afc892ca93c78ca3949230b64 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
  :named kinding_Tm_arrow_fab84e6afc892ca93c78ca3949230b64))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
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
; Lemma: FStar.Seq.Properties.snoc_slice_index
;;; Fact-ids: Name FStar.Seq.Properties.snoc_slice_index; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_9a97b1e6b8592dc7d674835070a48bbc @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(588,11-588,64); use=FStar.Seq.Properties.fsti(588,11-588,64)
     (=
      (FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 (Prims.op_Addition @x4 (BoxInt 1)))))
    :pattern
     ((FStar.Seq.Properties.snoc
       @u0
       @x1
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)
       (FStar.Seq.Base.index @u0 @x1 @x2 @x4)))
    :qid lemma_FStar.Seq.Properties.snoc_slice_index))
  :named lemma_FStar.Seq.Properties.snoc_slice_index))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Addition@tok) :named primitive_tot_fun_Prims.op_Addition))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Addition@tok @x0))
    :pattern ((ApplyTT Prims.op_Addition@tok @x0))
    :qid primitive_tot_fun_Prims.op_Addition.1))
  :named primitive_tot_fun_Prims.op_Addition.1))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@0
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@a
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@eq
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@reflexivity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@symmetry))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity
      (FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.EQ @u0 @x1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.EQ_@transitivity))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
         (ApplyTT (ApplyTT @x2 @x4) @x5))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,44)
             (ApplyTT (ApplyTT @x2 @x3) @x5)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
            (= @x6 @x1)))
          :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_08c147be678c982b4c352f75d8eec630 @x2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_interpretation_Tm_refine_08c147be678c982b4c352f75d8eec630))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,29)
            (ApplyTT (ApplyTT @x2 @x3) @x3)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
           (= @x4 @x1)))
         :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_interpretation_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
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
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Properties.fsti(365,31-365,44)
      (not (= (FStar.Seq.Base.length @u2 @x3 @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5d9696350a157477e21b91be2606dfff @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_interpretation_Tm_refine_5d9696350a157477e21b91be2606dfff))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(56,38-56,44); use=FStar.Seq.Properties.fsti(56,38-56,44)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(56,48-56,61); use=FStar.Seq.Properties.fsti(56,48-56,61)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_interpretation_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement_interpretation
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=FStar.IntegerIntervals.fst(35,42-35,78); use=FStar.IntegerIntervals.fst(35,42-35,78)
      (= @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named refinement_interpretation_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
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
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Properties.fsti(365,68-365,93)
      (=
       @x3
       (FStar.Seq.Properties.snoc
        @u2
        @x4
        (FStar.Pervasives.Native.fst @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)
        (FStar.Pervasives.Native.snd @u2 @u2 (FStar.Seq.Base.seq @u2 @x4) @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_interpretation_Tm_refine_b372a24d89856fd2323cc7a66e574377))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
         (ApplyTT (ApplyTT @x2 @x3) @x4))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,33)
             (ApplyTT (ApplyTT @x2 @x4) @x3)))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
            (= @x5 @x1)))
          :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d.1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b85d2a162d78f833de0a4223b666960d @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_interpretation_Tm_refine_b85d2a162d78f833de0a4223b666960d))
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
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.IntegerIntervals.fst(35,53-35,77); use=FStar.IntegerIntervals.fst(35,53-35,77)
      (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_interpretation_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,39-25,99)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_08c147be678c982b4c352f75d8eec630 @x0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
  :named refinement_kinding_Tm_refine_08c147be678c982b4c352f75d8eec630))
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
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_slice; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(158,88-158,104); use=FStar.Seq.Base.fsti(158,88-158,104)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
  :named refinement_kinding_Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,24-23,40)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
  :named refinement_kinding_Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a))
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
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Seq.Properties.fsti(365,22-365,46)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
  :named refinement_kinding_Tm_refine_5d9696350a157477e21b91be2606dfff))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,30-56,64); use=FStar.Seq.Properties.fsti(56,30-56,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
  :named refinement_kinding_Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d))
; refinement kinding
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,31-35,80); use=FStar.IntegerIntervals.fst(35,31-35,80)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_97ae7a69cd5f02d44d6644f169486ebb @x0 @x1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
  :named refinement_kinding_Tm_refine_97ae7a69cd5f02d44d6644f169486ebb))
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
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Properties.fsti(365,53-365,95)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x1 @x2) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
  :named refinement_kinding_Tm_refine_b372a24d89856fd2323cc7a66e574377))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,28-24,76)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_b85d2a162d78f833de0a4223b666960d @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
  :named refinement_kinding_Tm_refine_b85d2a162d78f833de0a4223b666960d))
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
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
; subterm ordering
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6); use=FStar.Algebra.CommMonoid.Equiv.fst(21,4-21,6)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
      (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.EQ @u1 @x2 @x3 @x4 @x5 @x6)
       (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x7)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.EQ))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2)
       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; name-token correspondence
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10); use=FStar.Algebra.CommMonoid.Equiv.fst(20,5-20,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1)
     (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.equiv@tok @u0) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.equiv@tok))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasType @x4 (FStar.Seq.Base.seq @u1 @x2))
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x2)))
     (HasType (FStar.Seq.Equiv.eq_of_seq.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.Seq.Equiv.eq_of_seq.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
  :named token_correspondence_FStar.Seq.Equiv.eq_of_seq.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6); use=FStar.Algebra.CommMonoid.Equiv.fst(22,4-22,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
      (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(38,5-38,13); use=FStar.IntegerIntervals.fst(38,5-38,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType
      (FStar.IntegerIntervals.interval @x0 @x1)
      (FStar.IntegerIntervals.interval_type @x0 @x1)))
    :pattern ((FStar.IntegerIntervals.interval @x0 @x1))
    :qid typing_FStar.IntegerIntervals.interval))
  :named typing_FStar.IntegerIntervals.interval))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval_condition; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(33,4-33,22); use=FStar.IntegerIntervals.fst(33,4-33,22)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int) (HasType @x2 Prims.int))
     (HasType (FStar.IntegerIntervals.interval_condition @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.IntegerIntervals.interval_condition @x0 @x1 @x2))
    :qid typing_FStar.IntegerIntervals.interval_condition))
  :named typing_FStar.IntegerIntervals.interval_condition))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,5-35,18); use=FStar.IntegerIntervals.fst(35,5-35,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (FStar.IntegerIntervals.interval_type @x0 @x1) (Tm_type (U_succ U_zero))))
    :pattern ((FStar.IntegerIntervals.interval_type @x0 @x1))
    :qid typing_FStar.IntegerIntervals.interval_type))
  :named typing_FStar.IntegerIntervals.interval_type))
; free var typing
;;; Fact-ids: Name FStar.IntegerIntervals.under; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(47,5-47,10); use=FStar.IntegerIntervals.fst(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType
      (FStar.IntegerIntervals.under @x0)
      (FStar.IntegerIntervals.interval_type (BoxInt 0) @x0)))
    :pattern ((FStar.IntegerIntervals.under @x0))
    :qid typing_FStar.IntegerIntervals.under))
  :named typing_FStar.IntegerIntervals.under))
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
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.fst))
  :named typing_FStar.Pervasives.Native.fst))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.snd; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(58,4-58,7); use=FStar.Pervasives.Native.fst(58,4-58,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
     (HasType (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4) @x3))
    :pattern ((FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.Pervasives.Native.snd))
  :named typing_FStar.Pervasives.Native.snd))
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
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Equiv.eq_of_seq))
  :named typing_FStar.Seq.Equiv.eq_of_seq))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)) (HasType @x3 @x1))
     (HasType (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.snoc))
  :named typing_FStar.Seq.Properties.snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.split; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(56,4-56,9); use=FStar.Seq.Properties.fsti(56,4-56,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d @u0 @x1 @x2)))
     (HasType
      (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2
       @u0
       @u0
       (FStar.Seq.Base.seq @u0 @x1)
       (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((FStar.Seq.Properties.split @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.split))
  :named typing_FStar.Seq.Properties.split))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.un_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,4-365,11); use=FStar.Seq.Properties.fsti(365,4-365,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_5d9696350a157477e21b91be2606dfff @u0 @x1)))
     (HasType
      (FStar.Seq.Properties.un_snoc @u0 @x1 @x2)
      (Tm_refine_b372a24d89856fd2323cc7a66e574377 @u0 @x2 @x1)))
    :pattern ((FStar.Seq.Properties.un_snoc @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.un_snoc))
  :named typing_FStar.Seq.Properties.un_snoc))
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
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! ;; def=Prims.fst(181,11-181,15); use=Prims.fst(181,11-181,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.prop) (HasType @x1 Prims.prop))
     (HasType (Prims.l_or @x0 @x1) Prims.prop))
    :pattern ((Prims.l_or @x0 @x1))
    :qid typing_Prims.l_or))
  :named typing_Prims.l_or))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_AmpAmp @x0 @x1) Prims.bool))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid typing_Prims.op_AmpAmp))
  :named typing_Prims.op_AmpAmp))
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
(declare-fun uu___115 () Universe)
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
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fst(55,4-57,31); use=FStar.Seq.Equiv.fst(58,2-59,70)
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
; x: seq c -> _: seq c -> prop
(declare-fun Tm_arrow_cafce16aaf16257258945af2b56b75fa (Universe Term) Term)
; kinding_Tm_arrow_cafce16aaf16257258945af2b56b75fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(31,63-31,68); use=FStar.Seq.Equiv.fst(58,2-59,70)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
  :named kinding_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(31,63-31,68); use=FStar.Seq.Equiv.fst(58,2-59,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u2 @x3)))
    :qid FStar.Seq.Equiv_pre_typing_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
  :named FStar.Seq.Equiv_pre_typing_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
; interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(31,63-31,68); use=FStar.Seq.Equiv.fst(58,2-59,70)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u1 @x2))
     (and
      ;; def=FStar.Seq.Equiv.fsti(31,63-31,68); use=FStar.Seq.Equiv.fst(58,2-59,70)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (HasType @x4 (FStar.Seq.Base.seq @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Seq.Equiv_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Equiv.fsti(31,63-31,68); use=FStar.Seq.Equiv.fst(58,2-59,70)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Seq.Equiv_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u1 @x2)))
    :qid FStar.Seq.Equiv_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
  :named FStar.Seq.Equiv_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_cf8b3b6108adfca956eec04849285e90))
  :named @kick_partial_app_cf8b3b6108adfca956eec04849285e90))

; i: under (length s1) -> Prims.GTot prop
(declare-fun Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 (Universe Term Term) Term)
; kinding_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(38,32-38,49); use=FStar.Seq.Equiv.fst(58,2-59,70)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
  :named kinding_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(38,32-38,49); use=FStar.Seq.Equiv.fst(58,2-59,70)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u2 @x3 @x4)))
    :qid FStar.Seq.Equiv_pre_typing_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
  :named FStar.Seq.Equiv_pre_typing_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
; interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(38,32-38,49); use=FStar.Seq.Equiv.fst(58,2-59,70)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Equiv.fsti(38,32-38,49); use=FStar.Seq.Equiv.fst(58,2-59,70)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Equiv_interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u1 @x2 @x3)))
    :qid FStar.Seq.Equiv_interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
  :named FStar.Seq.Equiv_interpretation_Tm_arrow_85694211cbf53f29602dfa37d2f14aa4))
(declare-fun Tm_abs_82d43647621f1c945c413c973ba1f3a4 (Universe Term Term Term Term) Term)
; typing_Tm_abs_82d43647621f1c945c413c973ba1f3a4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(38,20-38,84); use=FStar.Seq.Equiv.fst(59,29-59,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_82d43647621f1c945c413c973ba1f3a4 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_85694211cbf53f29602dfa37d2f14aa4 @u0 @x1 @x2))
    :pattern ((Tm_abs_82d43647621f1c945c413c973ba1f3a4 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_82d43647621f1c945c413c973ba1f3a4))
  :named typing_Tm_abs_82d43647621f1c945c413c973ba1f3a4))
; interpretation_Tm_abs_82d43647621f1c945c413c973ba1f3a4
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(38,20-38,84); use=FStar.Seq.Equiv.fst(59,29-59,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_82d43647621f1c945c413c973ba1f3a4 @u1 @x2 @x3 @x4 @x5) @x0)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2) @x4)
       (FStar.Seq.Base.index @u1 @x2 @x3 @x0))
      (FStar.Seq.Base.index @u1 @x2 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_82d43647621f1c945c413c973ba1f3a4 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_82d43647621f1c945c413c973ba1f3a4))
  :named interpretation_Tm_abs_82d43647621f1c945c413c973ba1f3a4))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(38,20-38,84); use=FStar.Seq.Equiv.fst(59,29-59,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u0 @x1 @x2))
       (Tm_abs_82d43647621f1c945c413c973ba1f3a4 @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Seq.Equiv.fsti(38,20-38,84); use=FStar.Seq.Equiv.fst(59,29-59,60)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u0 @x1 @x2)))
        ;; def=FStar.Seq.Equiv.fsti(38,52-38,83); use=FStar.Seq.Equiv.fst(59,29-59,60)
        (Valid
         ;; def=FStar.Seq.Equiv.fsti(38,52-38,83); use=FStar.Seq.Equiv.fst(59,29-59,60)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x3)
           (FStar.Seq.Base.index @u0 @x1 @x2 @x5))
          (FStar.Seq.Base.index @u0 @x1 @x4 @x5))))
       :qid l_quant_interp_20c2a04b0abd48fa69712b777b0cdd70.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u0 @x1 @x2))
        (Tm_abs_82d43647621f1c945c413c973ba1f3a4 @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_20c2a04b0abd48fa69712b777b0cdd70))
  :named l_quant_interp_20c2a04b0abd48fa69712b777b0cdd70))

(declare-fun Tm_abs_775245871e7d58b74630d389ffb811e5 (Universe Term Term) Term)
; typing_Tm_abs_775245871e7d58b74630d389ffb811e5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(37,20-38,84); use=FStar.Seq.Equiv.fst(59,29-59,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_775245871e7d58b74630d389ffb811e5 @u0 @x1 @x2)
     (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u0 @x1))
    :pattern ((Tm_abs_775245871e7d58b74630d389ffb811e5 @u0 @x1 @x2))
    :qid typing_Tm_abs_775245871e7d58b74630d389ffb811e5))
  :named typing_Tm_abs_775245871e7d58b74630d389ffb811e5))
; interpretation_Tm_abs_775245871e7d58b74630d389ffb811e5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(37,20-38,84); use=FStar.Seq.Equiv.fst(59,29-59,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_775245871e7d58b74630d389ffb811e5 @u2 @x3 @x4) @x0) @x1)
     (Prims.l_and
      (Prims.b2t
       (Prims.op_Equality
        Prims.nat
        (FStar.Seq.Base.length @u2 @x3 @x0)
        (FStar.Seq.Base.length @u2 @x3 @x1)))
      (Prims.l_Forall
       U_zero
       (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u2 @x3 @x0))
       (Tm_abs_82d43647621f1c945c413c973ba1f3a4 @u2 @x3 @x0 @x4 @x1))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_775245871e7d58b74630d389ffb811e5 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_775245871e7d58b74630d389ffb811e5))
  :named interpretation_Tm_abs_775245871e7d58b74630d389ffb811e5))









; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (s1: FStar.Seq.Base.seq c)
;   (s2: FStar.Seq.Base.seq c).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       Prims.hasEq Prims.nat /\
;       (FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 ==>
;         (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;             (FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s1) i ==>
;               i >= 0 /\ i < FStar.Seq.Base.length s1) /\
;             (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                 i == any_result ==>
;                 (forall (any_result: c).
;                     FStar.Seq.Base.index s1 i == any_result ==>
;                     FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s1) i ==>
;                     i >= 0 /\ i < FStar.Seq.Base.length s2))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 /\
;             (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                 eq.eq (FStar.Seq.Base.index s1 i) (FStar.Seq.Base.index s2 i)) <==>
;             FStar.Seq.Equiv.eq_of_seq eq s1 s2) ==>
;           p pure_result) ==>
;       (forall (s1: FStar.Seq.Base.seq c) (s2: FStar.Seq.Base.seq c).
;           (* - Could not prove post-condition *)
;           Prims.hasEq Prims.nat /\
;           (FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 ==>
;             (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                 (FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s1) i ==>
;                   i >= 0 /\ i < FStar.Seq.Base.length s1) /\
;                 (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                     i == any_result ==>
;                     (forall (any_result: c).
;                         FStar.Seq.Base.index s1 i == any_result ==>
;                         FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s1) i ==>
;                         i >= 0 /\ i < FStar.Seq.Base.length s2))))) /\
;       (forall (any_result: (x: FStar.Seq.Base.seq c -> _: FStar.Seq.Base.seq c -> Prims.prop)).
;           (fun s1 s2 ->
;               FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 /\
;               (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                   eq.eq (FStar.Seq.Base.index s1 i) (FStar.Seq.Base.index s2 i))) ==
;           any_result ==>
;           (forall (pure_result: Prims.unit).
;               (FStar.Seq.Equiv.eq_of_seq eq s1 s2 ==>
;                 FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 /\
;                 (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                     eq.eq (FStar.Seq.Base.index s1 i) (FStar.Seq.Base.index s2 i))) ==>
;               (forall (s1: FStar.Seq.Base.seq c) (s2: FStar.Seq.Base.seq c).
;                   (* - Could not prove post-condition *)
;                   Prims.hasEq Prims.nat /\
;                   (FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 ==>
;                     (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                         (FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s1) i ==>
;                           i >= 0 /\ i < FStar.Seq.Base.length s1) /\
;                         (forall (any_result:
;                             FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                             i == any_result ==>
;                             (forall (any_result: c).
;                                 FStar.Seq.Base.index s1 i == any_result ==>
;                                 FStar.IntegerIntervals.interval_condition 0
;                                   (FStar.Seq.Base.length s1)
;                                   i ==>
;                                 i >= 0 /\ i < FStar.Seq.Base.length s2))))) /\
;               (forall (any_result:
;                   (x: FStar.Seq.Base.seq c -> _: FStar.Seq.Base.seq c -> Prims.prop)).
;                   (fun s1 s2 ->
;                       FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 /\
;                       (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                           eq.eq (FStar.Seq.Base.index s1 i) (FStar.Seq.Base.index s2 i))) ==
;                   any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       (FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 /\
;                         (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;                             eq.eq (FStar.Seq.Base.index s1 i) (FStar.Seq.Base.index s2 i)) ==>
;                         FStar.Seq.Equiv.eq_of_seq eq s1 s2) ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_of_seq_condition’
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
       (HasType @x0 (Tm_type uu___115))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___115 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___115 @x0))
       (HasType @x3 (FStar.Seq.Base.seq uu___115 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Seq.Equiv.fst(58,2-59,70); use=FStar.Seq.Equiv.fst(58,2-59,70)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Seq.Equiv.fst(55,11-56,75); use=FStar.Seq.Equiv.fst(58,2-59,70)
          (and
           ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(55,12-55,18)
           (or
            label_1
            ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(58,2-59,70)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(58,2-59,70)
             (Prims.hasEq U_zero Prims.nat)))
           (implies
            ;; def=FStar.Seq.Equiv.fst(55,11-55,34); use=FStar.Seq.Equiv.fst(58,2-59,70)
            (= (FStar.Seq.Base.length uu___115 @x0 @x2) (FStar.Seq.Base.length uu___115 @x0 @x3))
            ;; def=FStar.Seq.Equiv.fst(55,11-56,75); use=FStar.Seq.Equiv.fst(58,2-59,70)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___115 @x0 @x2)))
               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(58,2-59,70)
               (and
                (implies
                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Equiv.fst(58,2-59,70)
                 (BoxBool_proj_0
                  (FStar.IntegerIntervals.interval_condition
                   (BoxInt 0)
                   (FStar.Seq.Base.length uu___115 @x0 @x2)
                   @x5))
                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,2-59,70)
                 (and
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(56,53-56,54)
                  (or
                   label_2
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(58,2-59,70)
                   (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(56,53-56,54)
                  (or
                   label_3
                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,2-59,70)
                   (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Seq.Base.length uu___115 @x0 @x2))))))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(58,2-59,70)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType
                     @x6
                     (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___115 @x0 @x2)))
                    ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Equiv.fst(58,2-59,70)
                    (= @x5 @x6))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(58,2-59,70)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 @x0)
                       ;; def=FStar.Seq.Equiv.fst(56,11-56,75); use=FStar.Seq.Equiv.fst(58,2-59,70)
                       (= (FStar.Seq.Base.index uu___115 @x0 @x2 @x5) @x7)
                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Equiv.fst(58,2-59,70)
                       (BoxBool_proj_0
                        (FStar.IntegerIntervals.interval_condition
                         (BoxInt 0)
                         (FStar.Seq.Base.length uu___115 @x0 @x2)
                         @x5)))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,2-59,70)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(56,72-56,73)
                       (or
                        label_4
                        ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(58,2-59,70)
                        (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(56,72-56,73)
                       (or
                        label_5
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,2-59,70)
                        (<
                         (BoxInt_proj_0 @x5)
                         (BoxInt_proj_0 (FStar.Seq.Base.length uu___115 @x0 @x3))))))
                     :qid @query.4)))
                  :qid @query.3))))
              :qid @query.2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(58,2-59,70)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_6 (HasType @x5 Prims.unit))
               ;; def=FStar.Seq.Equiv.fst(55,10-57,31); use=FStar.Seq.Equiv.fst(58,2-59,70)
               (or
                label_7
                ;; def=FStar.Seq.Equiv.fst(55,10-57,31); use=FStar.Seq.Equiv.fst(58,2-59,70)
                (iff
                 ;; def=FStar.Seq.Equiv.fst(55,11-56,75); use=FStar.Seq.Equiv.fst(58,2-59,70)
                 (and
                  ;; def=FStar.Seq.Equiv.fst(55,11-55,34); use=FStar.Seq.Equiv.fst(58,2-59,70)
                  (=
                   (FStar.Seq.Base.length uu___115 @x0 @x2)
                   (FStar.Seq.Base.length uu___115 @x0 @x3))
                  ;; def=FStar.Seq.Equiv.fst(56,11-56,75); use=FStar.Seq.Equiv.fst(58,2-59,70)
                  (forall ((@x6 Term))
                   (! (implies
                     (HasType
                      @x6
                      (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___115 @x0 @x2)))
                     ;; def=FStar.Seq.Equiv.fst(56,43-56,74); use=FStar.Seq.Equiv.fst(58,2-59,70)
                     (Valid
                      ;; def=FStar.Seq.Equiv.fst(56,43-56,74); use=FStar.Seq.Equiv.fst(58,2-59,70)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___115)
                          @x0)
                         @x1)
                        (FStar.Seq.Base.index uu___115 @x0 @x2 @x6))
                       (FStar.Seq.Base.index uu___115 @x0 @x3 @x6))))
                    :qid @query.7)))
                 ;; def=FStar.Seq.Equiv.fst(57,12-57,30); use=FStar.Seq.Equiv.fst(58,2-59,70)
                 (Valid
                  ;; def=FStar.Seq.Equiv.fst(57,12-57,30); use=FStar.Seq.Equiv.fst(58,2-59,70)
                  (FStar.Seq.Equiv.eq_of_seq uu___115 @x0 @x1 @x2 @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(58,2-59,70)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(58,2-59,70)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(58,2-59,70)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(58,2-59,70)
                (ApplyTT @x4 @x5)))
             :qid @query.6)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(58,2-59,70)
          (and
           ;; def=FStar.Seq.Equiv.fst(58,2-59,70); use=FStar.Seq.Equiv.fst(58,2-59,70)
           (forall ((@x5 Term) (@x6 Term))
            (! (implies
              (and
               (HasType @x5 (FStar.Seq.Base.seq uu___115 @x0))
               (HasType @x6 (FStar.Seq.Base.seq uu___115 @x0)))
              ;; def=FStar.Seq.Equiv.fst(58,29-58,55); use=FStar.Seq.Equiv.fst(58,29-58,55)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(58,29-58,55)
               (or
                label_8
                ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(58,29-58,55)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(58,29-58,55)
                 (Prims.hasEq U_zero Prims.nat)))
               (implies
                ;; def=FStar.Seq.Equiv.fsti(33,19-33,40); use=FStar.Seq.Equiv.fst(58,29-58,55)
                (= (FStar.Seq.Base.length uu___115 @x0 @x5) (FStar.Seq.Base.length uu___115 @x0 @x6))
                ;; def=FStar.Seq.Equiv.fst(58,29-58,55); use=FStar.Seq.Equiv.fst(58,29-58,55)
                (forall ((@x7 Term))
                 (! (implies
                   (HasType
                    @x7
                    (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___115 @x0 @x5)))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(58,29-58,55)
                   (and
                    (implies
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Equiv.fst(58,29-58,55)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       (BoxInt 0)
                       (FStar.Seq.Base.length uu___115 @x0 @x5)
                       @x7))
                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,29-58,55)
                     (and
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(34,61-34,62)
                      (or
                       label_9
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(58,29-58,55)
                       (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fsti(34,61-34,62)
                      (or
                       label_10
                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,29-58,55)
                       (<
                        (BoxInt_proj_0 @x7)
                        (BoxInt_proj_0 (FStar.Seq.Base.length uu___115 @x0 @x5))))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(58,29-58,55)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType
                         @x8
                         (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___115 @x0 @x5)))
                        ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Equiv.fst(58,29-58,55)
                        (= @x7 @x8))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(58,29-58,55)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 @x0)
                           ;; def=FStar.Seq.Equiv.fst(58,29-58,55); use=FStar.Seq.Equiv.fst(58,29-58,55)
                           (= (FStar.Seq.Base.index uu___115 @x0 @x5 @x7) @x9)
                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Equiv.fst(58,29-58,55)
                           (BoxBool_proj_0
                            (FStar.IntegerIntervals.interval_condition
                             (BoxInt 0)
                             (FStar.Seq.Base.length uu___115 @x0 @x5)
                             @x7)))
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,29-58,55)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(34,80-34,81)
                           (or
                            label_11
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(58,29-58,55)
                            (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fsti(34,80-34,81)
                           (or
                            label_12
                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(58,29-58,55)
                            (<
                             (BoxInt_proj_0 @x7)
                             (BoxInt_proj_0 (FStar.Seq.Base.length uu___115 @x0 @x6))))))
                         :qid @query.11)))
                      :qid @query.10))))
                  :qid @query.9)))))
             :qid @query.8))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(58,2-59,70)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (Tm_arrow_cafce16aaf16257258945af2b56b75fa uu___115 @x0))
               ;; def=FStar.Classical.fsti(58,11-58,12); use=FStar.Seq.Equiv.fst(58,2-59,70)
               (= (Tm_abs_775245871e7d58b74630d389ffb811e5 uu___115 @x0 @x1) @x5))
              ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(58,12-58,27)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType @x6 Prims.unit)
                  ;; def=FStar.Classical.fsti(62,12-62,29); use=FStar.Seq.Equiv.fst(58,12-58,27)
                  (implies
                   ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Seq.Equiv.fst(58,12-58,27)
                   (Valid
                    ;; def=FStar.Classical.fsti(62,13-62,18); use=FStar.Seq.Equiv.fst(58,12-58,27)
                    (FStar.Seq.Equiv.eq_of_seq uu___115 @x0 @x1 @x2 @x3))
                   ;; def=FStar.Seq.Equiv.fsti(33,19-34,83); use=FStar.Seq.Equiv.fst(58,12-58,27)
                   (and
                    ;; def=FStar.Seq.Equiv.fsti(33,19-33,40); use=FStar.Seq.Equiv.fst(58,12-58,27)
                    (=
                     (FStar.Seq.Base.length uu___115 @x0 @x2)
                     (FStar.Seq.Base.length uu___115 @x0 @x3))
                    ;; def=FStar.Seq.Equiv.fsti(34,19-34,83); use=FStar.Seq.Equiv.fst(58,12-58,27)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType
                        @x7
                        (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___115 @x0 @x2)))
                       ;; def=FStar.Seq.Equiv.fsti(34,51-34,82); use=FStar.Seq.Equiv.fst(58,12-58,27)
                       (Valid
                        ;; def=FStar.Seq.Equiv.fsti(34,51-34,82); use=FStar.Seq.Equiv.fst(58,12-58,27)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT
                            (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___115)
                            @x0)
                           @x1)
                          (FStar.Seq.Base.index uu___115 @x0 @x2 @x7))
                         (FStar.Seq.Base.index uu___115 @x0 @x3 @x7))))
                      :qid @query.14)))))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(58,2-59,70)
                 (and
                  ;; def=FStar.Seq.Equiv.fst(58,2-59,70); use=FStar.Seq.Equiv.fst(58,2-59,70)
                  (forall ((@x7 Term) (@x8 Term))
                   (! (implies
                     (and
                      (HasType @x7 (FStar.Seq.Base.seq uu___115 @x0))
                      (HasType @x8 (FStar.Seq.Base.seq uu___115 @x0)))
                     ;; def=FStar.Seq.Equiv.fst(59,29-59,60); use=FStar.Seq.Equiv.fst(59,29-59,60)
                     (and
                      ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(59,29-59,60)
                      (or
                       label_13
                       ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(59,29-59,60)
                       (Valid
                        ;; def=Prims.fst(90,23-90,30); use=FStar.Seq.Equiv.fst(59,29-59,60)
                        (Prims.hasEq U_zero Prims.nat)))
                      (implies
                       ;; def=FStar.Seq.Equiv.fsti(37,20-37,43); use=FStar.Seq.Equiv.fst(59,29-59,60)
                       (=
                        (FStar.Seq.Base.length uu___115 @x0 @x7)
                        (FStar.Seq.Base.length uu___115 @x0 @x8))
                       ;; def=FStar.Seq.Equiv.fst(59,29-59,60); use=FStar.Seq.Equiv.fst(59,29-59,60)
                       (forall ((@x9 Term))
                        (! (implies
                          (HasType
                           @x9
                           (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___115 @x0 @x7)))
                          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(59,29-59,60)
                          (and
                           (implies
                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Equiv.fst(59,29-59,60)
                            (BoxBool_proj_0
                             (FStar.IntegerIntervals.interval_condition
                              (BoxInt 0)
                              (FStar.Seq.Base.length uu___115 @x0 @x7)
                              @x9))
                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(59,29-59,60)
                            (and
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(38,62-38,63)
                             (or
                              label_14
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(59,29-59,60)
                              (>= (BoxInt_proj_0 @x9) (BoxInt_proj_0 (BoxInt 0))))
                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fsti(38,62-38,63)
                             (or
                              label_15
                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(59,29-59,60)
                              (<
                               (BoxInt_proj_0 @x9)
                               (BoxInt_proj_0 (FStar.Seq.Base.length uu___115 @x0 @x7))))))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(59,29-59,60)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType
                                @x10
                                (FStar.IntegerIntervals.under
                                 (FStar.Seq.Base.length uu___115 @x0 @x7)))
                               ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Seq.Equiv.fst(59,29-59,60)
                               (= @x9 @x10))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(59,29-59,60)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType @x11 @x0)
                                  ;; def=FStar.Seq.Equiv.fst(59,29-59,60); use=FStar.Seq.Equiv.fst(59,29-59,60)
                                  (= (FStar.Seq.Base.index uu___115 @x0 @x7 @x9) @x11)
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Equiv.fst(59,29-59,60)
                                  (BoxBool_proj_0
                                   (FStar.IntegerIntervals.interval_condition
                                    (BoxInt 0)
                                    (FStar.Seq.Base.length uu___115 @x0 @x7)
                                    @x9)))
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(59,29-59,60)
                                 (and
                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(38,81-38,82)
                                  (or
                                   label_16
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(59,29-59,60)
                                   (>= (BoxInt_proj_0 @x9) (BoxInt_proj_0 (BoxInt 0))))
                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fsti(38,81-38,82)
                                  (or
                                   label_17
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Seq.Equiv.fst(59,29-59,60)
                                   (<
                                    (BoxInt_proj_0 @x9)
                                    (BoxInt_proj_0 (FStar.Seq.Base.length uu___115 @x0 @x8))))))
                                :qid @query.18)))
                             :qid @query.17))))
                         :qid @query.16)))))
                    :qid @query.15))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(58,2-59,70)
                  (forall ((@x7 Term))
                   (! (implies
                     (and
                      (HasType @x7 (Tm_arrow_cafce16aaf16257258945af2b56b75fa uu___115 @x0))
                      ;; def=FStar.Classical.fsti(58,8-58,9); use=FStar.Seq.Equiv.fst(58,2-59,70)
                      (= (Tm_abs_775245871e7d58b74630d389ffb811e5 uu___115 @x0 @x1) @x7))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(59,12-59,27)
                     (forall ((@x8 Term))
                      (! (implies
                        (and
                         (HasType @x8 Prims.unit)
                         ;; def=FStar.Classical.fsti(62,12-62,29); use=FStar.Seq.Equiv.fst(59,12-59,27)
                         (implies
                          ;; def=FStar.Seq.Equiv.fsti(37,20-38,84); use=FStar.Seq.Equiv.fst(59,12-59,27)
                          (and
                           ;; def=FStar.Seq.Equiv.fsti(37,20-37,43); use=FStar.Seq.Equiv.fst(59,12-59,27)
                           (=
                            (FStar.Seq.Base.length uu___115 @x0 @x2)
                            (FStar.Seq.Base.length uu___115 @x0 @x3))
                           ;; def=FStar.Seq.Equiv.fsti(38,20-38,84); use=FStar.Seq.Equiv.fst(59,12-59,27)
                           (forall ((@x9 Term))
                            (! (implies
                              (HasType
                               @x9
                               (FStar.IntegerIntervals.under
                                (FStar.Seq.Base.length uu___115 @x0 @x2)))
                              ;; def=FStar.Seq.Equiv.fsti(38,52-38,83); use=FStar.Seq.Equiv.fst(59,12-59,27)
                              (Valid
                               ;; def=FStar.Seq.Equiv.fsti(38,52-38,83); use=FStar.Seq.Equiv.fst(59,12-59,27)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___115)
                                   @x0)
                                  @x1)
                                 (FStar.Seq.Base.index uu___115 @x0 @x2 @x9))
                                (FStar.Seq.Base.index uu___115 @x0 @x3 @x9))))
                             :qid @query.21)))
                          ;; def=FStar.Classical.fsti(62,23-62,28); use=FStar.Seq.Equiv.fst(59,12-59,27)
                          (Valid
                           ;; def=FStar.Classical.fsti(62,23-62,28); use=FStar.Seq.Equiv.fst(59,12-59,27)
                           (FStar.Seq.Equiv.eq_of_seq uu___115 @x0 @x1 @x2 @x3))))
                        ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(59,12-59,27)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(59,12-59,27)
                         (ApplyTT @x4 @x8)))
                       :qid @query.20)))
                    :qid @query.19))))
                :qid @query.13)))
             :qid @query.12))))
         :qid @query.5))))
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

; QUERY ID: (FStar.Seq.Equiv.eq_of_seq_condition, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_GreaterThan (Term Term) Term)
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
(push) ;; push{1
; universe local constant
(declare-fun uu___353 () Universe)
; c : Type (Type)
(declare-fun x_df5ce44731ead08bcafaf6815873c1c0_1 () Term)
; binder_x_df5ce44731ead08bcafaf6815873c1c0_1
;;; Fact-ids: 
(assert
 (! (HasType x_df5ce44731ead08bcafaf6815873c1c0_1 (Tm_type uu___353))
  :named binder_x_df5ce44731ead08bcafaf6815873c1c0_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv c (FStar.Algebra.CommMonoid.Equiv.equiv c)
(declare-fun x_6e769f2b2909095b37cf29b073c5d2c0_2 () Term)
; binder_x_6e769f2b2909095b37cf29b073c5d2c0_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_6e769f2b2909095b37cf29b073c5d2c0_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___353 x_df5ce44731ead08bcafaf6815873c1c0_1))
  :named binder_x_6e769f2b2909095b37cf29b073c5d2c0_2))
; s : FStar.Seq.Base.seq c (FStar.Seq.Base.seq c)
(declare-fun x_21ddd39a4b95e800ea438c357b7b36b3_3 () Term)
; binder_x_21ddd39a4b95e800ea438c357b7b36b3_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_21ddd39a4b95e800ea438c357b7b36b3_3
   (FStar.Seq.Base.seq uu___353 x_df5ce44731ead08bcafaf6815873c1c0_1))
  :named binder_x_21ddd39a4b95e800ea438c357b7b36b3_3))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Seq.Equiv.eq_of_seq_reflexivity (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Seq.Equiv.eq_of_seq_reflexivity@tok (Universe) Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(64,2-67,21)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f))
  :named refinement_kinding_Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(64,2-67,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_df5ce44731ead08bcafaf6815873c1c0_1)
        x_df5ce44731ead08bcafaf6815873c1c0_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Equiv.fst(64,2-67,21)
      (=
       x_21ddd39a4b95e800ea438c357b7b36b3_3
       (FStar.Seq.Properties.snoc
        @u2
        x_df5ce44731ead08bcafaf6815873c1c0_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_df5ce44731ead08bcafaf6815873c1c0_1)
         x_df5ce44731ead08bcafaf6815873c1c0_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_df5ce44731ead08bcafaf6815873c1c0_1)
         x_df5ce44731ead08bcafaf6815873c1c0_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f @u2)))
    :qid refinement_interpretation_Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f))
  :named refinement_interpretation_Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f))
; haseq for Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(64,2-67,21)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_df5ce44731ead08bcafaf6815873c1c0_1)
        x_df5ce44731ead08bcafaf6815873c1c0_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f @u0))))
    :qid haseqTm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f))
  :named haseqTm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_2fa1e59db3322135ac2480b08d2ab5a1))
  :named @kick_partial_app_2fa1e59db3322135ac2480b08d2ab5a1))
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit). FStar.Seq.Equiv.eq_of_seq eq s s ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (FStar.Seq.Base.length s > 0 == true ==>
;         FStar.Seq.Base.length s <> 0 /\
;         (forall (any_result: FStar.Seq.Base.seq c).
;             s == any_result ==>
;             (forall (any_result:
;                 r:
;                 (FStar.Seq.Base.seq c & c)
;                   { s ==
;                     FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                       (FStar.Pervasives.Native.snd r) }).
;                 FStar.Seq.Properties.un_snoc s == any_result ==>
;                 (forall (b: FStar.Seq.Base.seq c) (b: c).
;                     any_result == (b, b) ==>
;                     FStar.Seq.Base.length b << FStar.Seq.Base.length s /\
;                     (forall (any_result: FStar.Seq.Base.seq c).
;                         b == any_result ==>
;                         (forall (pure_result: Prims.unit).
;                             FStar.Seq.Equiv.eq_of_seq eq b b ==>
;                             (forall (pure_result: Prims.unit). eq.eq b b ==> k pure_result))))))) /\
;       (~(FStar.Seq.Base.length s > 0 = true) ==>
;         (forall (b: Prims.bool).
;             FStar.Seq.Base.length s > 0 == b ==> (forall (any_result: Prims.unit). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec eq_of_seq_reflexivity’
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
   ;; def=FStar.Seq.Equiv.fst(64,2-67,21); use=FStar.Seq.Equiv.fst(64,2-67,21)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(64,2-67,21)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Seq.Equiv.fst(62,19-62,35); use=FStar.Seq.Equiv.fst(64,2-67,21)
           (or
            label_2
            ;; def=FStar.Seq.Equiv.fst(62,19-62,35); use=FStar.Seq.Equiv.fst(64,2-67,21)
            (Valid
             ;; def=FStar.Seq.Equiv.fst(62,19-62,35); use=FStar.Seq.Equiv.fst(64,2-67,21)
             (FStar.Seq.Equiv.eq_of_seq
              uu___353
              x_df5ce44731ead08bcafaf6815873c1c0_1
              x_6e769f2b2909095b37cf29b073c5d2c0_2
              x_21ddd39a4b95e800ea438c357b7b36b3_3
              x_21ddd39a4b95e800ea438c357b7b36b3_3))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(64,2-67,21)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(64,2-67,21)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(64,2-67,21)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(64,2-67,21)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Equiv.fst(64,2-67,21)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Equiv.fst(64,2-67,21)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Equiv.fst(64,2-67,21)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Equiv.fst(64,2-67,21)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Equiv.fst(64,2-67,21)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Equiv.fst(64,2-67,21)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Equiv.fst(64,2-67,21)
         (and
          (implies
           ;; def=FStar.Seq.Equiv.fst(64,5-64,17); use=FStar.Seq.Equiv.fst(64,5-64,17)
           (=
            (Prims.op_GreaterThan
             (FStar.Seq.Base.length
              uu___353
              x_df5ce44731ead08bcafaf6815873c1c0_1
              x_21ddd39a4b95e800ea438c357b7b36b3_3)
             (BoxInt 0))
            (BoxBool true))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(64,2-67,21)
           (and
            ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(65,27-65,28)
            (or
             label_3
             ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(65,27-65,28)
             (not
              (=
               (FStar.Seq.Base.length
                uu___353
                x_df5ce44731ead08bcafaf6815873c1c0_1
                x_21ddd39a4b95e800ea438c357b7b36b3_3)
               (BoxInt 0))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(64,2-67,21)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.Seq.Base.seq uu___353 x_df5ce44731ead08bcafaf6815873c1c0_1))
                ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(64,2-67,21)
                (= x_21ddd39a4b95e800ea438c357b7b36b3_3 @x2))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(64,2-67,21)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Tm_refine_96ea56d4bdadbf6a894e7e363fd4ab8f uu___353))
                   ;; def=FStar.Seq.Equiv.fst(65,6-65,28); use=FStar.Seq.Equiv.fst(65,6-65,28)
                   (=
                    (FStar.Seq.Properties.un_snoc
                     uu___353
                     x_df5ce44731ead08bcafaf6815873c1c0_1
                     x_21ddd39a4b95e800ea438c357b7b36b3_3)
                    @x3))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(64,2-67,21)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (FStar.Seq.Base.seq uu___353 x_df5ce44731ead08bcafaf6815873c1c0_1))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(64,2-67,21)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 x_df5ce44731ead08bcafaf6815873c1c0_1)
                         ;; def=FStar.Seq.Equiv.fst(65,6-65,16); use=FStar.Seq.Equiv.fst(65,6-65,16)
                         (=
                          @x3
                          (FStar.Pervasives.Native.Mktuple2
                           uu___353
                           uu___353
                           (FStar.Seq.Base.seq uu___353 x_df5ce44731ead08bcafaf6815873c1c0_1)
                           x_df5ce44731ead08bcafaf6815873c1c0_1
                           @x4
                           @x5)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(64,2-67,21)
                        (and
                         ;; def=FStar.Seq.Equiv.fst(64,2-67,21); use=FStar.Seq.Equiv.fst(66,30-66,34)
                         (or
                          label_4
                          ;; def=FStar.Seq.Equiv.fst(64,2-67,21); use=FStar.Seq.Equiv.fst(66,30-66,34)
                          (Valid
                           ;; def=FStar.Seq.Equiv.fst(64,2-67,21); use=FStar.Seq.Equiv.fst(66,30-66,34)
                           (Prims.precedes
                            U_zero
                            U_zero
                            Prims.nat
                            Prims.nat
                            (FStar.Seq.Base.length uu___353 x_df5ce44731ead08bcafaf6815873c1c0_1 @x4)
                            (FStar.Seq.Base.length
                             uu___353
                             x_df5ce44731ead08bcafaf6815873c1c0_1
                             x_21ddd39a4b95e800ea438c357b7b36b3_3))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(64,2-67,21)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (FStar.Seq.Base.seq uu___353 x_df5ce44731ead08bcafaf6815873c1c0_1))
                             ;; def=FStar.Seq.Equiv.fsti(46,51-46,52); use=FStar.Seq.Equiv.fst(64,2-67,21)
                             (= @x4 @x6))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(66,2-66,23)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.Seq.Equiv.fsti(47,19-47,35); use=FStar.Seq.Equiv.fst(66,2-66,23)
                                (Valid
                                 ;; def=FStar.Seq.Equiv.fsti(47,19-47,35); use=FStar.Seq.Equiv.fst(66,2-66,23)
                                 (FStar.Seq.Equiv.eq_of_seq
                                  uu___353
                                  x_df5ce44731ead08bcafaf6815873c1c0_1
                                  x_6e769f2b2909095b37cf29b073c5d2c0_2
                                  @x4
                                  @x4)))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(67,5-67,16)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.unit)
                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Seq.Equiv.fst(67,5-67,16)
                                   (Valid
                                    ;; def=FStar.Algebra.CommMonoid.Equiv.fst(23,30-23,40); use=FStar.Seq.Equiv.fst(67,5-67,16)
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                         uu___353)
                                        x_df5ce44731ead08bcafaf6815873c1c0_1)
                                       x_6e769f2b2909095b37cf29b073c5d2c0_2)
                                      @x5)
                                     @x5)))
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(67,5-67,16)
                                  (Valid
                                   ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(67,5-67,16)
                                   (ApplyTT @x1 @x8)))
                                 :qid @query.10)))
                              :qid @query.9)))
                           :qid @query.8))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5)))
              :qid @query.4))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Equiv.fst(64,2-67,21)
           (not
            ;; def=FStar.Seq.Equiv.fst(64,5-64,17); use=FStar.Seq.Equiv.fst(64,5-64,17)
            (=
             (Prims.op_GreaterThan
              (FStar.Seq.Base.length
               uu___353
               x_df5ce44731ead08bcafaf6815873c1c0_1
               x_21ddd39a4b95e800ea438c357b7b36b3_3)
              (BoxInt 0))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(64,2-67,21)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Seq.Equiv.fst(64,2-67,21); use=FStar.Seq.Equiv.fst(64,2-67,21)
               (=
                (Prims.op_GreaterThan
                 (FStar.Seq.Base.length
                  uu___353
                  x_df5ce44731ead08bcafaf6815873c1c0_1
                  x_21ddd39a4b95e800ea438c357b7b36b3_3)
                 (BoxInt 0))
                @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(64,2-67,21)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Equiv.fst(64,2-67,21)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Equiv.fst(64,2-67,21)
                  (ApplyTT @x1 @x3)))
                :qid @query.12)))
             :qid @query.11)))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Equiv.eq_of_seq_reflexivity, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___479 () Universe)
; c : Type (Type)
(declare-fun x_245de86f7f19c04e20af3078994fdab0_1 () Term)
; binder_x_245de86f7f19c04e20af3078994fdab0_1
;;; Fact-ids: 
(assert
 (! (HasType x_245de86f7f19c04e20af3078994fdab0_1 (Tm_type uu___479))
  :named binder_x_245de86f7f19c04e20af3078994fdab0_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv c (FStar.Algebra.CommMonoid.Equiv.equiv c)
(declare-fun x_7ba1c6c697d3e3ddd636c22a1cd7f614_2 () Term)
; binder_x_7ba1c6c697d3e3ddd636c22a1cd7f614_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_7ba1c6c697d3e3ddd636c22a1cd7f614_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___479 x_245de86f7f19c04e20af3078994fdab0_1))
  :named binder_x_7ba1c6c697d3e3ddd636c22a1cd7f614_2))
; s1 : FStar.Seq.Base.seq c (FStar.Seq.Base.seq c)
(declare-fun x_984ce6b46c61a1857daf9c10a7ed419c_3 () Term)
; binder_x_984ce6b46c61a1857daf9c10a7ed419c_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_984ce6b46c61a1857daf9c10a7ed419c_3
   (FStar.Seq.Base.seq uu___479 x_245de86f7f19c04e20af3078994fdab0_1))
  :named binder_x_984ce6b46c61a1857daf9c10a7ed419c_3))
; s2 : FStar.Seq.Base.seq c (FStar.Seq.Base.seq c)
(declare-fun x_984ce6b46c61a1857daf9c10a7ed419c_4 () Term)
; binder_x_984ce6b46c61a1857daf9c10a7ed419c_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_984ce6b46c61a1857daf9c10a7ed419c_4
   (FStar.Seq.Base.seq uu___479 x_245de86f7f19c04e20af3078994fdab0_1))
  :named binder_x_984ce6b46c61a1857daf9c10a7ed419c_4))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Seq.Equiv.eq_of_seq_symmetry (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Seq.Equiv.eq_of_seq_symmetry@tok (Universe) Term)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_0386b7595220acd10258e0e3742928bf (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(73,2-77,23)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_0386b7595220acd10258e0e3742928bf @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_0386b7595220acd10258e0e3742928bf @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_0386b7595220acd10258e0e3742928bf))
  :named refinement_kinding_Tm_refine_0386b7595220acd10258e0e3742928bf))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(73,2-77,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0386b7595220acd10258e0e3742928bf @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_245de86f7f19c04e20af3078994fdab0_1)
        x_245de86f7f19c04e20af3078994fdab0_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Equiv.fst(73,2-77,23)
      (=
       x_984ce6b46c61a1857daf9c10a7ed419c_3
       (FStar.Seq.Properties.snoc
        @u2
        x_245de86f7f19c04e20af3078994fdab0_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_245de86f7f19c04e20af3078994fdab0_1)
         x_245de86f7f19c04e20af3078994fdab0_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_245de86f7f19c04e20af3078994fdab0_1)
         x_245de86f7f19c04e20af3078994fdab0_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0386b7595220acd10258e0e3742928bf @u2)))
    :qid refinement_interpretation_Tm_refine_0386b7595220acd10258e0e3742928bf))
  :named refinement_interpretation_Tm_refine_0386b7595220acd10258e0e3742928bf))
; haseq for Tm_refine_0386b7595220acd10258e0e3742928bf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(73,2-77,23)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_0386b7595220acd10258e0e3742928bf @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_245de86f7f19c04e20af3078994fdab0_1)
        x_245de86f7f19c04e20af3078994fdab0_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_0386b7595220acd10258e0e3742928bf @u0))))
    :qid haseqTm_refine_0386b7595220acd10258e0e3742928bf))
  :named haseqTm_refine_0386b7595220acd10258e0e3742928bf))
(declare-fun Tm_refine_1010c76882f48b89a1965fc86506eb12 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(73,2-77,23)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_1010c76882f48b89a1965fc86506eb12 @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_1010c76882f48b89a1965fc86506eb12 @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_1010c76882f48b89a1965fc86506eb12))
  :named refinement_kinding_Tm_refine_1010c76882f48b89a1965fc86506eb12))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(73,2-77,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1010c76882f48b89a1965fc86506eb12 @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_245de86f7f19c04e20af3078994fdab0_1)
        x_245de86f7f19c04e20af3078994fdab0_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Equiv.fst(73,2-77,23)
      (=
       x_984ce6b46c61a1857daf9c10a7ed419c_4
       (FStar.Seq.Properties.snoc
        @u2
        x_245de86f7f19c04e20af3078994fdab0_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_245de86f7f19c04e20af3078994fdab0_1)
         x_245de86f7f19c04e20af3078994fdab0_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_245de86f7f19c04e20af3078994fdab0_1)
         x_245de86f7f19c04e20af3078994fdab0_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1010c76882f48b89a1965fc86506eb12 @u2)))
    :qid refinement_interpretation_Tm_refine_1010c76882f48b89a1965fc86506eb12))
  :named refinement_interpretation_Tm_refine_1010c76882f48b89a1965fc86506eb12))
; haseq for Tm_refine_1010c76882f48b89a1965fc86506eb12
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(73,2-77,23)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_1010c76882f48b89a1965fc86506eb12 @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_245de86f7f19c04e20af3078994fdab0_1)
        x_245de86f7f19c04e20af3078994fdab0_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_1010c76882f48b89a1965fc86506eb12 @u0))))
    :qid haseqTm_refine_1010c76882f48b89a1965fc86506eb12))
  :named haseqTm_refine_1010c76882f48b89a1965fc86506eb12))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_b8659e03bc302a057318f2b4bed7f10f))
  :named @kick_partial_app_b8659e03bc302a057318f2b4bed7f10f))

; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.Seq.Equiv.eq_of_seq eq s1 s2 /\
;   (forall (pure_result: Prims.unit). FStar.Seq.Equiv.eq_of_seq eq s2 s1 ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (FStar.Seq.Base.length s1 > 0 == true ==>
;         FStar.Seq.Base.length s1 <> 0 /\
;         (forall (any_result: FStar.Seq.Base.seq c).
;             s1 == any_result ==>
;             (forall (any_result:
;                 r:
;                 (FStar.Seq.Base.seq c & c)
;                   { s1 ==
;                     FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                       (FStar.Pervasives.Native.snd r) }).
;                 FStar.Seq.Properties.un_snoc s1 == any_result ==>
;                 (forall (b: FStar.Seq.Base.seq c) (b: c).
;                     any_result == (b, b) ==>
;                     FStar.Seq.Base.length s2 <> 0 /\
;                     (forall (any_result: FStar.Seq.Base.seq c).
;                         s2 == any_result ==>
;                         (forall (any_result:
;                             r:
;                             (FStar.Seq.Base.seq c & c)
;                               { s2 ==
;                                 FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                   (FStar.Pervasives.Native.snd r) }).
;                             FStar.Seq.Properties.un_snoc s2 == any_result ==>
;                             (forall (b: FStar.Seq.Base.seq c) (b: c).
;                                 any_result == (b, b) ==>
;                                 FStar.Seq.Base.length b << FStar.Seq.Base.length s1 /\
;                                 (forall (any_result: FStar.Seq.Base.seq c).
;                                     b == any_result ==>
;                                     FStar.Seq.Equiv.eq_of_seq eq b b /\
;                                     (forall (pure_result: Prims.unit).
;                                         FStar.Seq.Equiv.eq_of_seq eq b b ==>
;                                         eq.eq b b /\
;                                         (forall (pure_result: Prims.unit).
;                                             eq.eq b b ==> k pure_result)))))))))) /\
;       (~(FStar.Seq.Base.length s1 > 0 = true) ==>
;         (forall (b: Prims.bool).
;             FStar.Seq.Base.length s1 > 0 == b ==> (forall (any_result: Prims.unit). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec eq_of_seq_symmetry’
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
   ;; def=FStar.Seq.Equiv.fst(73,2-77,23); use=FStar.Seq.Equiv.fst(73,2-77,23)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.Seq.Equiv.fst(70,20-70,38); use=FStar.Seq.Equiv.fst(73,2-77,23)
       (Valid
        ;; def=FStar.Seq.Equiv.fst(70,20-70,38); use=FStar.Seq.Equiv.fst(73,2-77,23)
        (FStar.Seq.Equiv.eq_of_seq
         uu___479
         x_245de86f7f19c04e20af3078994fdab0_1
         x_7ba1c6c697d3e3ddd636c22a1cd7f614_2
         x_984ce6b46c61a1857daf9c10a7ed419c_3
         x_984ce6b46c61a1857daf9c10a7ed419c_4))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(73,2-77,23)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Seq.Equiv.fst(71,19-71,37); use=FStar.Seq.Equiv.fst(73,2-77,23)
           (or
            label_2
            ;; def=FStar.Seq.Equiv.fst(71,19-71,37); use=FStar.Seq.Equiv.fst(73,2-77,23)
            (Valid
             ;; def=FStar.Seq.Equiv.fst(71,19-71,37); use=FStar.Seq.Equiv.fst(73,2-77,23)
             (FStar.Seq.Equiv.eq_of_seq
              uu___479
              x_245de86f7f19c04e20af3078994fdab0_1
              x_7ba1c6c697d3e3ddd636c22a1cd7f614_2
              x_984ce6b46c61a1857daf9c10a7ed419c_4
              x_984ce6b46c61a1857daf9c10a7ed419c_3))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(73,2-77,23)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(73,2-77,23)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(73,2-77,23)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(73,2-77,23)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Equiv.fst(73,2-77,23)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Equiv.fst(73,2-77,23)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Equiv.fst(73,2-77,23)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Equiv.fst(73,2-77,23)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Equiv.fst(73,2-77,23)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Equiv.fst(73,2-77,23)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Equiv.fst(73,2-77,23)
         (and
          (implies
           ;; def=FStar.Seq.Equiv.fst(73,5-73,18); use=FStar.Seq.Equiv.fst(73,5-73,18)
           (=
            (Prims.op_GreaterThan
             (FStar.Seq.Base.length
              uu___479
              x_245de86f7f19c04e20af3078994fdab0_1
              x_984ce6b46c61a1857daf9c10a7ed419c_3)
             (BoxInt 0))
            (BoxBool true))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(73,2-77,23)
           (and
            ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(74,27-74,29)
            (or
             label_3
             ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(74,27-74,29)
             (not
              (=
               (FStar.Seq.Base.length
                uu___479
                x_245de86f7f19c04e20af3078994fdab0_1
                x_984ce6b46c61a1857daf9c10a7ed419c_3)
               (BoxInt 0))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.Seq.Base.seq uu___479 x_245de86f7f19c04e20af3078994fdab0_1))
                ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(73,2-77,23)
                (= x_984ce6b46c61a1857daf9c10a7ed419c_3 @x2))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Tm_refine_0386b7595220acd10258e0e3742928bf uu___479))
                   ;; def=FStar.Seq.Equiv.fst(74,6-74,29); use=FStar.Seq.Equiv.fst(74,6-74,29)
                   (=
                    (FStar.Seq.Properties.un_snoc
                     uu___479
                     x_245de86f7f19c04e20af3078994fdab0_1
                     x_984ce6b46c61a1857daf9c10a7ed419c_3)
                    @x3))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(73,2-77,23)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (FStar.Seq.Base.seq uu___479 x_245de86f7f19c04e20af3078994fdab0_1))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(73,2-77,23)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 x_245de86f7f19c04e20af3078994fdab0_1)
                         ;; def=FStar.Seq.Equiv.fst(74,6-74,16); use=FStar.Seq.Equiv.fst(74,6-74,16)
                         (=
                          @x3
                          (FStar.Pervasives.Native.Mktuple2
                           uu___479
                           uu___479
                           (FStar.Seq.Base.seq uu___479 x_245de86f7f19c04e20af3078994fdab0_1)
                           x_245de86f7f19c04e20af3078994fdab0_1
                           @x4
                           @x5)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(73,2-77,23)
                        (and
                         ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(75,27-75,29)
                         (or
                          label_4
                          ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(75,27-75,29)
                          (not
                           (=
                            (FStar.Seq.Base.length
                             uu___479
                             x_245de86f7f19c04e20af3078994fdab0_1
                             x_984ce6b46c61a1857daf9c10a7ed419c_4)
                            (BoxInt 0))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (FStar.Seq.Base.seq uu___479 x_245de86f7f19c04e20af3078994fdab0_1))
                             ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(73,2-77,23)
                             (= x_984ce6b46c61a1857daf9c10a7ed419c_4 @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 (Tm_refine_1010c76882f48b89a1965fc86506eb12 uu___479))
                                ;; def=FStar.Seq.Equiv.fst(75,6-75,29); use=FStar.Seq.Equiv.fst(75,6-75,29)
                                (=
                                 (FStar.Seq.Properties.un_snoc
                                  uu___479
                                  x_245de86f7f19c04e20af3078994fdab0_1
                                  x_984ce6b46c61a1857daf9c10a7ed419c_4)
                                 @x7))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(73,2-77,23)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType
                                   @x8
                                   (FStar.Seq.Base.seq uu___479 x_245de86f7f19c04e20af3078994fdab0_1))
                                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(73,2-77,23)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 x_245de86f7f19c04e20af3078994fdab0_1)
                                      ;; def=FStar.Seq.Equiv.fst(75,6-75,16); use=FStar.Seq.Equiv.fst(75,6-75,16)
                                      (=
                                       @x7
                                       (FStar.Pervasives.Native.Mktuple2
                                        uu___479
                                        uu___479
                                        (FStar.Seq.Base.seq
                                         uu___479
                                         x_245de86f7f19c04e20af3078994fdab0_1)
                                        x_245de86f7f19c04e20af3078994fdab0_1
                                        @x8
                                        @x9)))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(73,2-77,23)
                                     (and
                                      ;; def=FStar.Seq.Equiv.fst(73,2-77,23); use=FStar.Seq.Equiv.fst(76,32-76,36)
                                      (or
                                       label_5
                                       ;; def=FStar.Seq.Equiv.fst(73,2-77,23); use=FStar.Seq.Equiv.fst(76,32-76,36)
                                       (Valid
                                        ;; def=FStar.Seq.Equiv.fst(73,2-77,23); use=FStar.Seq.Equiv.fst(76,32-76,36)
                                        (Prims.precedes
                                         U_zero
                                         U_zero
                                         Prims.nat
                                         Prims.nat
                                         (FStar.Seq.Base.length
                                          uu___479
                                          x_245de86f7f19c04e20af3078994fdab0_1
                                          @x4)
                                         (FStar.Seq.Base.length
                                          uu___479
                                          x_245de86f7f19c04e20af3078994fdab0_1
                                          x_984ce6b46c61a1857daf9c10a7ed419c_3))))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x10
                                           (FStar.Seq.Base.seq
                                            uu___479
                                            x_245de86f7f19c04e20af3078994fdab0_1))
                                          ;; def=FStar.Seq.Equiv.fsti(49,51-49,53); use=FStar.Seq.Equiv.fst(73,2-77,23)
                                          (= @x8 @x10))
                                         ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Equiv.fst(76,2-76,20)
                                         (and
                                          ;; def=FStar.Seq.Equiv.fsti(50,20-50,38); use=FStar.Seq.Equiv.fst(76,2-76,20)
                                          (or
                                           label_6
                                           ;; def=FStar.Seq.Equiv.fsti(50,20-50,38); use=FStar.Seq.Equiv.fst(76,2-76,20)
                                           (Valid
                                            ;; def=FStar.Seq.Equiv.fsti(50,20-50,38); use=FStar.Seq.Equiv.fst(76,2-76,20)
                                            (FStar.Seq.Equiv.eq_of_seq
                                             uu___479
                                             x_245de86f7f19c04e20af3078994fdab0_1
                                             x_7ba1c6c697d3e3ddd636c22a1cd7f614_2
                                             @x4
                                             @x8)))
                                          ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(76,2-76,20)
                                          (forall ((@x11 Term))
                                           (! (implies
                                             (and
                                              (HasType @x11 Prims.unit)
                                              ;; def=FStar.Seq.Equiv.fsti(51,19-51,37); use=FStar.Seq.Equiv.fst(76,2-76,20)
                                              (Valid
                                               ;; def=FStar.Seq.Equiv.fsti(51,19-51,37); use=FStar.Seq.Equiv.fst(76,2-76,20)
                                               (FStar.Seq.Equiv.eq_of_seq
                                                uu___479
                                                x_245de86f7f19c04e20af3078994fdab0_1
                                                x_7ba1c6c697d3e3ddd636c22a1cd7f614_2
                                                @x8
                                                @x4)))
                                             ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                             (and
                                              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                              (or
                                               label_7
                                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                               (Valid
                                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                     uu___479)
                                                    x_245de86f7f19c04e20af3078994fdab0_1)
                                                   x_7ba1c6c697d3e3ddd636c22a1cd7f614_2)
                                                  @x5)
                                                 @x9)))
                                              ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x12 Prims.unit)
                                                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                                  (Valid
                                                   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                        uu___479)
                                                       x_245de86f7f19c04e20af3078994fdab0_1)
                                                      x_7ba1c6c697d3e3ddd636c22a1cd7f614_2)
                                                     @x9)
                                                    @x5)))
                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                                 (Valid
                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(77,5-77,13)
                                                  (ApplyTT @x1 @x12)))
                                                :qid @query.14))))
                                            :qid @query.13))))
                                        :qid @query.12))))
                                    :qid @query.11)))
                                 :qid @query.10)))
                              :qid @query.9)))
                           :qid @query.8))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5)))
              :qid @query.4))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Equiv.fst(73,2-77,23)
           (not
            ;; def=FStar.Seq.Equiv.fst(73,5-73,18); use=FStar.Seq.Equiv.fst(73,5-73,18)
            (=
             (Prims.op_GreaterThan
              (FStar.Seq.Base.length
               uu___479
               x_245de86f7f19c04e20af3078994fdab0_1
               x_984ce6b46c61a1857daf9c10a7ed419c_3)
              (BoxInt 0))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(73,2-77,23)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Seq.Equiv.fst(73,2-77,23); use=FStar.Seq.Equiv.fst(73,2-77,23)
               (=
                (Prims.op_GreaterThan
                 (FStar.Seq.Base.length
                  uu___479
                  x_245de86f7f19c04e20af3078994fdab0_1
                  x_984ce6b46c61a1857daf9c10a7ed419c_3)
                 (BoxInt 0))
                @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Equiv.fst(73,2-77,23)
                  (ApplyTT @x1 @x3)))
                :qid @query.16)))
             :qid @query.15)))))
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

; QUERY ID: (FStar.Seq.Equiv.eq_of_seq_symmetry, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___625 () Universe)
; c : Type (Type)
(declare-fun x_ab689618d8a6e834351aeba73aee0b08_1 () Term)
; binder_x_ab689618d8a6e834351aeba73aee0b08_1
;;; Fact-ids: 
(assert
 (! (HasType x_ab689618d8a6e834351aeba73aee0b08_1 (Tm_type uu___625))
  :named binder_x_ab689618d8a6e834351aeba73aee0b08_1))
; eq : FStar.Algebra.CommMonoid.Equiv.equiv c (FStar.Algebra.CommMonoid.Equiv.equiv c)
(declare-fun x_d612c6e3b0b06d5fd3833bb73e11fc70_2 () Term)
; binder_x_d612c6e3b0b06d5fd3833bb73e11fc70_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_d612c6e3b0b06d5fd3833bb73e11fc70_2
   (FStar.Algebra.CommMonoid.Equiv.equiv uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
  :named binder_x_d612c6e3b0b06d5fd3833bb73e11fc70_2))
; s1 : FStar.Seq.Base.seq c (FStar.Seq.Base.seq c)
(declare-fun x_ff574fbf563f3a32f3b2d66de7836c2a_3 () Term)
; binder_x_ff574fbf563f3a32f3b2d66de7836c2a_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_ff574fbf563f3a32f3b2d66de7836c2a_3
   (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
  :named binder_x_ff574fbf563f3a32f3b2d66de7836c2a_3))
; s2 : FStar.Seq.Base.seq c (FStar.Seq.Base.seq c)
(declare-fun x_ff574fbf563f3a32f3b2d66de7836c2a_4 () Term)
; binder_x_ff574fbf563f3a32f3b2d66de7836c2a_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_ff574fbf563f3a32f3b2d66de7836c2a_4
   (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
  :named binder_x_ff574fbf563f3a32f3b2d66de7836c2a_4))
; s3 : FStar.Seq.Base.seq c (FStar.Seq.Base.seq c)
(declare-fun x_ff574fbf563f3a32f3b2d66de7836c2a_5 () Term)
; binder_x_ff574fbf563f3a32f3b2d66de7836c2a_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_ff574fbf563f3a32f3b2d66de7836c2a_5
   (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
  :named binder_x_ff574fbf563f3a32f3b2d66de7836c2a_5))
; Uninterpreted function symbol for impure function
(declare-fun FStar.Seq.Equiv.eq_of_seq_transitivity (Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun FStar.Seq.Equiv.eq_of_seq_transitivity@tok (Universe) Term)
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
(declare-fun Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc))
  :named refinement_kinding_Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
        x_ab689618d8a6e834351aeba73aee0b08_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Equiv.fst(83,2-88,32)
      (=
       x_ff574fbf563f3a32f3b2d66de7836c2a_3
       (FStar.Seq.Properties.snoc
        @u2
        x_ab689618d8a6e834351aeba73aee0b08_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
         x_ab689618d8a6e834351aeba73aee0b08_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
         x_ab689618d8a6e834351aeba73aee0b08_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc @u2)))
    :qid refinement_interpretation_Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc))
  :named refinement_interpretation_Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc))
; haseq for Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_ab689618d8a6e834351aeba73aee0b08_1)
        x_ab689618d8a6e834351aeba73aee0b08_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc @u0))))
    :qid haseqTm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc))
  :named haseqTm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc))
(declare-fun Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a))
  :named refinement_kinding_Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
        x_ab689618d8a6e834351aeba73aee0b08_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Equiv.fst(83,2-88,32)
      (=
       x_ff574fbf563f3a32f3b2d66de7836c2a_4
       (FStar.Seq.Properties.snoc
        @u2
        x_ab689618d8a6e834351aeba73aee0b08_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
         x_ab689618d8a6e834351aeba73aee0b08_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
         x_ab689618d8a6e834351aeba73aee0b08_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a @u2)))
    :qid refinement_interpretation_Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a))
  :named refinement_interpretation_Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a))
; haseq for Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_ab689618d8a6e834351aeba73aee0b08_1)
        x_ab689618d8a6e834351aeba73aee0b08_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a @u0))))
    :qid haseqTm_refine_3a72cbf548bde707fd9dbdfc14c0d35a))
  :named haseqTm_refine_3a72cbf548bde707fd9dbdfc14c0d35a))
(declare-fun Tm_refine_a7bd43fa19f1a613cabf2197508308e1 (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_a7bd43fa19f1a613cabf2197508308e1 @u0) (Tm_type (U_max @u0 @u0)))
    :pattern ((HasType (Tm_refine_a7bd43fa19f1a613cabf2197508308e1 @u0) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_a7bd43fa19f1a613cabf2197508308e1))
  :named refinement_kinding_Tm_refine_a7bd43fa19f1a613cabf2197508308e1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a7bd43fa19f1a613cabf2197508308e1 @u2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        @u2
        @u2
        (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
        x_ab689618d8a6e834351aeba73aee0b08_1))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Seq.Equiv.fst(83,2-88,32)
      (=
       x_ff574fbf563f3a32f3b2d66de7836c2a_5
       (FStar.Seq.Properties.snoc
        @u2
        x_ab689618d8a6e834351aeba73aee0b08_1
        (FStar.Pervasives.Native.fst
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
         x_ab689618d8a6e834351aeba73aee0b08_1
         @x1)
        (FStar.Pervasives.Native.snd
         @u2
         @u2
         (FStar.Seq.Base.seq @u2 x_ab689618d8a6e834351aeba73aee0b08_1)
         x_ab689618d8a6e834351aeba73aee0b08_1
         @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a7bd43fa19f1a613cabf2197508308e1 @u2)))
    :qid refinement_interpretation_Tm_refine_a7bd43fa19f1a613cabf2197508308e1))
  :named refinement_interpretation_Tm_refine_a7bd43fa19f1a613cabf2197508308e1))
; haseq for Tm_refine_a7bd43fa19f1a613cabf2197508308e1
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(83,2-88,32)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_a7bd43fa19f1a613cabf2197508308e1 @u0)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2
        @u0
        @u0
        (FStar.Seq.Base.seq @u0 x_ab689618d8a6e834351aeba73aee0b08_1)
        x_ab689618d8a6e834351aeba73aee0b08_1))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_a7bd43fa19f1a613cabf2197508308e1 @u0))))
    :qid haseqTm_refine_a7bd43fa19f1a613cabf2197508308e1))
  :named haseqTm_refine_a7bd43fa19f1a613cabf2197508308e1))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_659ce3685f92563ccc459cb314711a4a))
  :named @kick_partial_app_659ce3685f92563ccc459cb314711a4a))


; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   FStar.Seq.Equiv.eq_of_seq eq s1 s2 /\ FStar.Seq.Equiv.eq_of_seq eq s2 s3 /\
;   (forall (pure_result: Prims.unit). FStar.Seq.Equiv.eq_of_seq eq s1 s3 ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (FStar.Seq.Base.length s1 > 0 == true ==>
;         FStar.Seq.Base.length s1 <> 0 /\
;         (forall (any_result: FStar.Seq.Base.seq c).
;             s1 == any_result ==>
;             (forall (any_result:
;                 r:
;                 (FStar.Seq.Base.seq c & c)
;                   { s1 ==
;                     FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                       (FStar.Pervasives.Native.snd r) }).
;                 FStar.Seq.Properties.un_snoc s1 == any_result ==>
;                 (forall (b: FStar.Seq.Base.seq c) (b: c).
;                     any_result == (b, b) ==>
;                     FStar.Seq.Base.length s2 <> 0 /\
;                     (forall (any_result: FStar.Seq.Base.seq c).
;                         s2 == any_result ==>
;                         (forall (any_result:
;                             r:
;                             (FStar.Seq.Base.seq c & c)
;                               { s2 ==
;                                 FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                   (FStar.Pervasives.Native.snd r) }).
;                             FStar.Seq.Properties.un_snoc s2 == any_result ==>
;                             (forall (b: FStar.Seq.Base.seq c) (b: c).
;                                 any_result == (b, b) ==>
;                                 FStar.Seq.Base.length s3 <> 0 /\
;                                 (forall (any_result: FStar.Seq.Base.seq c).
;                                     s3 == any_result ==>
;                                     (forall (any_result:
;                                         r:
;                                         (FStar.Seq.Base.seq c & c)
;                                           { s3 ==
;                                             FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r
;                                               )
;                                               (FStar.Pervasives.Native.snd r) }).
;                                         FStar.Seq.Properties.un_snoc s3 == any_result ==>
;                                         (forall (b: FStar.Seq.Base.seq c) (b: c).
;                                             any_result == (b, b) ==>
;                                             FStar.Seq.Base.length b << FStar.Seq.Base.length s1 /\
;                                             (forall (any_result: FStar.Seq.Base.seq c).
;                                                 b == any_result ==>
;                                                 FStar.Seq.Equiv.eq_of_seq eq b b /\
;                                                 FStar.Seq.Equiv.eq_of_seq eq b b /\
;                                                 (forall (pure_result: Prims.unit).
;                                                     FStar.Seq.Equiv.eq_of_seq eq b b ==>
;                                                     eq.eq b b /\ eq.eq b b /\
;                                                     (forall (pure_result: Prims.unit).
;                                                         eq.eq b b ==> k pure_result))))))))))))) /\
;       (~(FStar.Seq.Base.length s1 > 0 = true) ==>
;         (forall (b: Prims.bool).
;             FStar.Seq.Base.length s1 > 0 == b ==> (forall (any_result: Prims.unit). k any_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec eq_of_seq_transitivity’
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
   ;; def=FStar.Seq.Equiv.fst(83,2-88,32); use=FStar.Seq.Equiv.fst(83,2-88,32)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=FStar.Seq.Equiv.fst(80,20-80,38); use=FStar.Seq.Equiv.fst(83,2-88,32)
       (Valid
        ;; def=FStar.Seq.Equiv.fst(80,20-80,38); use=FStar.Seq.Equiv.fst(83,2-88,32)
        (FStar.Seq.Equiv.eq_of_seq
         uu___625
         x_ab689618d8a6e834351aeba73aee0b08_1
         x_d612c6e3b0b06d5fd3833bb73e11fc70_2
         x_ff574fbf563f3a32f3b2d66de7836c2a_3
         x_ff574fbf563f3a32f3b2d66de7836c2a_4))
       ;; def=FStar.Seq.Equiv.fst(80,42-80,60); use=FStar.Seq.Equiv.fst(83,2-88,32)
       (Valid
        ;; def=FStar.Seq.Equiv.fst(80,42-80,60); use=FStar.Seq.Equiv.fst(83,2-88,32)
        (FStar.Seq.Equiv.eq_of_seq
         uu___625
         x_ab689618d8a6e834351aeba73aee0b08_1
         x_d612c6e3b0b06d5fd3833bb73e11fc70_2
         x_ff574fbf563f3a32f3b2d66de7836c2a_4
         x_ff574fbf563f3a32f3b2d66de7836c2a_5))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(83,2-88,32)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=FStar.Seq.Equiv.fst(81,19-81,37); use=FStar.Seq.Equiv.fst(83,2-88,32)
           (or
            label_2
            ;; def=FStar.Seq.Equiv.fst(81,19-81,37); use=FStar.Seq.Equiv.fst(83,2-88,32)
            (Valid
             ;; def=FStar.Seq.Equiv.fst(81,19-81,37); use=FStar.Seq.Equiv.fst(83,2-88,32)
             (FStar.Seq.Equiv.eq_of_seq
              uu___625
              x_ab689618d8a6e834351aeba73aee0b08_1
              x_d612c6e3b0b06d5fd3833bb73e11fc70_2
              x_ff574fbf563f3a32f3b2d66de7836c2a_3
              x_ff574fbf563f3a32f3b2d66de7836c2a_5))))
          ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(83,2-88,32)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(83,2-88,32)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(83,2-88,32)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(83,2-88,32)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Equiv.fst(83,2-88,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=FStar.Seq.Equiv.fst(83,2-88,32)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Equiv.fst(83,2-88,32)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=FStar.Seq.Equiv.fst(83,2-88,32)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Equiv.fst(83,2-88,32)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Equiv.fst(83,2-88,32)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Equiv.fst(83,2-88,32)
         (and
          (implies
           ;; def=FStar.Seq.Equiv.fst(83,5-83,18); use=FStar.Seq.Equiv.fst(83,5-83,18)
           (=
            (Prims.op_GreaterThan
             (FStar.Seq.Base.length
              uu___625
              x_ab689618d8a6e834351aeba73aee0b08_1
              x_ff574fbf563f3a32f3b2d66de7836c2a_3)
             (BoxInt 0))
            (BoxBool true))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(83,2-88,32)
           (and
            ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(84,27-84,29)
            (or
             label_3
             ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(84,27-84,29)
             (not
              (=
               (FStar.Seq.Base.length
                uu___625
                x_ab689618d8a6e834351aeba73aee0b08_1
                x_ff574fbf563f3a32f3b2d66de7836c2a_3)
               (BoxInt 0))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType @x2 (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
                ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(83,2-88,32)
                (= x_ff574fbf563f3a32f3b2d66de7836c2a_3 @x2))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Tm_refine_2bdfc5eb95fa9d3d720cb22b8eb20edc uu___625))
                   ;; def=FStar.Seq.Equiv.fst(84,6-84,29); use=FStar.Seq.Equiv.fst(84,6-84,29)
                   (=
                    (FStar.Seq.Properties.un_snoc
                     uu___625
                     x_ab689618d8a6e834351aeba73aee0b08_1
                     x_ff574fbf563f3a32f3b2d66de7836c2a_3)
                    @x3))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(83,2-88,32)
                  (forall ((@x4 Term))
                   (! (implies
                     (HasType @x4 (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(83,2-88,32)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 x_ab689618d8a6e834351aeba73aee0b08_1)
                         ;; def=FStar.Seq.Equiv.fst(84,6-84,16); use=FStar.Seq.Equiv.fst(84,6-84,16)
                         (=
                          @x3
                          (FStar.Pervasives.Native.Mktuple2
                           uu___625
                           uu___625
                           (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1)
                           x_ab689618d8a6e834351aeba73aee0b08_1
                           @x4
                           @x5)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(83,2-88,32)
                        (and
                         ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(85,27-85,29)
                         (or
                          label_4
                          ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(85,27-85,29)
                          (not
                           (=
                            (FStar.Seq.Base.length
                             uu___625
                             x_ab689618d8a6e834351aeba73aee0b08_1
                             x_ff574fbf563f3a32f3b2d66de7836c2a_4)
                            (BoxInt 0))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
                             ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(83,2-88,32)
                             (= x_ff574fbf563f3a32f3b2d66de7836c2a_4 @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 (Tm_refine_3a72cbf548bde707fd9dbdfc14c0d35a uu___625))
                                ;; def=FStar.Seq.Equiv.fst(85,6-85,29); use=FStar.Seq.Equiv.fst(85,6-85,29)
                                (=
                                 (FStar.Seq.Properties.un_snoc
                                  uu___625
                                  x_ab689618d8a6e834351aeba73aee0b08_1
                                  x_ff574fbf563f3a32f3b2d66de7836c2a_4)
                                 @x7))
                               ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(83,2-88,32)
                               (forall ((@x8 Term))
                                (! (implies
                                  (HasType
                                   @x8
                                   (FStar.Seq.Base.seq uu___625 x_ab689618d8a6e834351aeba73aee0b08_1))
                                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 x_ab689618d8a6e834351aeba73aee0b08_1)
                                      ;; def=FStar.Seq.Equiv.fst(85,6-85,16); use=FStar.Seq.Equiv.fst(85,6-85,16)
                                      (=
                                       @x7
                                       (FStar.Pervasives.Native.Mktuple2
                                        uu___625
                                        uu___625
                                        (FStar.Seq.Base.seq
                                         uu___625
                                         x_ab689618d8a6e834351aeba73aee0b08_1)
                                        x_ab689618d8a6e834351aeba73aee0b08_1
                                        @x8
                                        @x9)))
                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                     (and
                                      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(86,27-86,29)
                                      (or
                                       label_5
                                       ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(86,27-86,29)
                                       (not
                                        (=
                                         (FStar.Seq.Base.length
                                          uu___625
                                          x_ab689618d8a6e834351aeba73aee0b08_1
                                          x_ff574fbf563f3a32f3b2d66de7836c2a_5)
                                         (BoxInt 0))))
                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x10
                                           (FStar.Seq.Base.seq
                                            uu___625
                                            x_ab689618d8a6e834351aeba73aee0b08_1))
                                          ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                          (= x_ff574fbf563f3a32f3b2d66de7836c2a_5 @x10))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                         (forall ((@x11 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x11
                                              (Tm_refine_a7bd43fa19f1a613cabf2197508308e1 uu___625))
                                             ;; def=FStar.Seq.Equiv.fst(86,6-86,29); use=FStar.Seq.Equiv.fst(86,6-86,29)
                                             (=
                                              (FStar.Seq.Properties.un_snoc
                                               uu___625
                                               x_ab689618d8a6e834351aeba73aee0b08_1
                                               x_ff574fbf563f3a32f3b2d66de7836c2a_5)
                                              @x11))
                                            ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                            (forall ((@x12 Term))
                                             (! (implies
                                               (HasType
                                                @x12
                                                (FStar.Seq.Base.seq
                                                 uu___625
                                                 x_ab689618d8a6e834351aeba73aee0b08_1))
                                               ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x13
                                                    x_ab689618d8a6e834351aeba73aee0b08_1)
                                                   ;; def=FStar.Seq.Equiv.fst(86,6-86,16); use=FStar.Seq.Equiv.fst(86,6-86,16)
                                                   (=
                                                    @x11
                                                    (FStar.Pervasives.Native.Mktuple2
                                                     uu___625
                                                     uu___625
                                                     (FStar.Seq.Base.seq
                                                      uu___625
                                                      x_ab689618d8a6e834351aeba73aee0b08_1)
                                                     x_ab689618d8a6e834351aeba73aee0b08_1
                                                     @x12
                                                     @x13)))
                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                                  (and
                                                   ;; def=FStar.Seq.Equiv.fst(83,2-88,32); use=FStar.Seq.Equiv.fst(87,41-87,45)
                                                   (or
                                                    label_6
                                                    ;; def=FStar.Seq.Equiv.fst(83,2-88,32); use=FStar.Seq.Equiv.fst(87,41-87,45)
                                                    (Valid
                                                     ;; def=FStar.Seq.Equiv.fst(83,2-88,32); use=FStar.Seq.Equiv.fst(87,41-87,45)
                                                     (Prims.precedes
                                                      U_zero
                                                      U_zero
                                                      Prims.nat
                                                      Prims.nat
                                                      (FStar.Seq.Base.length
                                                       uu___625
                                                       x_ab689618d8a6e834351aeba73aee0b08_1
                                                       @x4)
                                                      (FStar.Seq.Base.length
                                                       uu___625
                                                       x_ab689618d8a6e834351aeba73aee0b08_1
                                                       x_ff574fbf563f3a32f3b2d66de7836c2a_3))))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                                   (forall ((@x14 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x14
                                                        (FStar.Seq.Base.seq
                                                         uu___625
                                                         x_ab689618d8a6e834351aeba73aee0b08_1))
                                                       ;; def=FStar.Seq.Equiv.fsti(53,58-53,60); use=FStar.Seq.Equiv.fst(83,2-88,32)
                                                       (= @x12 @x14))
                                                      ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                      (and
                                                       ;; def=FStar.Seq.Equiv.fsti(54,20-54,38); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                       (or
                                                        label_7
                                                        ;; def=FStar.Seq.Equiv.fsti(54,20-54,38); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                        (Valid
                                                         ;; def=FStar.Seq.Equiv.fsti(54,20-54,38); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                         (FStar.Seq.Equiv.eq_of_seq
                                                          uu___625
                                                          x_ab689618d8a6e834351aeba73aee0b08_1
                                                          x_d612c6e3b0b06d5fd3833bb73e11fc70_2
                                                          @x4
                                                          @x8)))
                                                       ;; def=FStar.Seq.Equiv.fsti(54,42-54,60); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                       (or
                                                        label_8
                                                        ;; def=FStar.Seq.Equiv.fsti(54,42-54,60); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                        (Valid
                                                         ;; def=FStar.Seq.Equiv.fsti(54,42-54,60); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                         (FStar.Seq.Equiv.eq_of_seq
                                                          uu___625
                                                          x_ab689618d8a6e834351aeba73aee0b08_1
                                                          x_d612c6e3b0b06d5fd3833bb73e11fc70_2
                                                          @x8
                                                          @x12)))
                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                       (forall ((@x15 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x15 Prims.unit)
                                                           ;; def=FStar.Seq.Equiv.fsti(55,19-55,37); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                           (Valid
                                                            ;; def=FStar.Seq.Equiv.fsti(55,19-55,37); use=FStar.Seq.Equiv.fst(87,2-87,24)
                                                            (FStar.Seq.Equiv.eq_of_seq
                                                             uu___625
                                                             x_ab689618d8a6e834351aeba73aee0b08_1
                                                             x_d612c6e3b0b06d5fd3833bb73e11fc70_2
                                                             @x4
                                                             @x12)))
                                                          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                          (and
                                                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                           (or
                                                            label_9
                                                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                            (Valid
                                                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,56-25,64); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                  uu___625)
                                                                 x_ab689618d8a6e834351aeba73aee0b08_1)
                                                                x_d612c6e3b0b06d5fd3833bb73e11fc70_2)
                                                               @x5)
                                                              @x9)))
                                                           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                           (or
                                                            label_10
                                                            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                            (Valid
                                                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,68-25,76); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                  uu___625)
                                                                 x_ab689618d8a6e834351aeba73aee0b08_1)
                                                                x_d612c6e3b0b06d5fd3833bb73e11fc70_2)
                                                               @x9)
                                                              @x13)))
                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                           (forall ((@x16 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x16 Prims.unit)
                                                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                               (Valid
                                                                ;; def=FStar.Algebra.CommMonoid.Equiv.fst(25,88-25,98); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                     uu___625)
                                                                    x_ab689618d8a6e834351aeba73aee0b08_1)
                                                                   x_d612c6e3b0b06d5fd3833bb73e11fc70_2)
                                                                  @x5)
                                                                 @x13)))
                                                              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                              (Valid
                                                               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(88,5-88,17)
                                                               (ApplyTT @x1 @x16)))
                                                             :qid @query.18))))
                                                         :qid @query.17))))
                                                     :qid @query.16))))
                                                 :qid @query.15)))
                                              :qid @query.14)))
                                           :qid @query.13)))
                                        :qid @query.12))))
                                    :qid @query.11)))
                                 :qid @query.10)))
                              :qid @query.9)))
                           :qid @query.8))))
                       :qid @query.7)))
                    :qid @query.6)))
                 :qid @query.5)))
              :qid @query.4))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Equiv.fst(83,2-88,32)
           (not
            ;; def=FStar.Seq.Equiv.fst(83,5-83,18); use=FStar.Seq.Equiv.fst(83,5-83,18)
            (=
             (Prims.op_GreaterThan
              (FStar.Seq.Base.length
               uu___625
               x_ab689618d8a6e834351aeba73aee0b08_1
               x_ff574fbf563f3a32f3b2d66de7836c2a_3)
              (BoxInt 0))
             (BoxBool true)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Equiv.fst(83,2-88,32)
           (forall ((@x2 Term))
            (! (implies
              (and
               (HasType @x2 Prims.bool)
               ;; def=FStar.Seq.Equiv.fst(83,2-88,32); use=FStar.Seq.Equiv.fst(83,2-88,32)
               (=
                (Prims.op_GreaterThan
                 (FStar.Seq.Base.length
                  uu___625
                  x_ab689618d8a6e834351aeba73aee0b08_1
                  x_ff574fbf563f3a32f3b2d66de7836c2a_3)
                 (BoxInt 0))
                @x2))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
              (forall ((@x3 Term))
               (! (implies
                 (HasType @x3 Prims.unit)
                 ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
                 (Valid
                  ;; def=Prims.fst(419,90-419,102); use=FStar.Seq.Equiv.fst(83,2-88,32)
                  (ApplyTT @x1 @x3)))
                :qid @query.20)))
             :qid @query.19)))))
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

; QUERY ID: (FStar.Seq.Equiv.eq_of_seq_transitivity, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Equiv.eq_of_seq@tok (Universe) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.squash (Term) Term)
; eq: CE.equiv c -> s1: seq c -> s2: seq c -> Tot prop
(declare-fun Tm_arrow_dc64235162f2dd4d0c93a258e17213f9 (Universe) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_fb5904c7fade9e6ff06aa16678e3345c (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Seq.Equiv.seq_equiv; Namespace FStar.Seq.Equiv
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Seq.Equiv.eq_of_seq@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_251d938c69a145139c0124a4bc91d28d))
  :named @kick_partial_app_251d938c69a145139c0124a4bc91d28d))
; interpretation_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(29,25-29,50); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dc64235162f2dd4d0c93a258e17213f9 @u1))
     (and
      ;; def=FStar.Seq.Equiv.fsti(29,25-29,50); use=FStar.Seq.Equiv.fst(26,8-26,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Seq.Base.seq @u1 @x2))
          (HasType @x5 (FStar.Seq.Base.seq @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid FStar.Seq.Equiv_interpretation_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9.1))
      (IsTotFun @x0)
      ;; def=FStar.Seq.Equiv.fsti(29,25-29,50); use=FStar.Seq.Equiv.fst(26,8-26,17)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Seq.Equiv_interpretation_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9.2))
      ;; def=FStar.Seq.Equiv.fsti(29,25-29,50); use=FStar.Seq.Equiv.fst(26,8-26,17)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Seq.Equiv_interpretation_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9.3))
      ;; def=FStar.Seq.Equiv.fsti(29,25-29,50); use=FStar.Seq.Equiv.fst(26,8-26,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Seq.Base.seq @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Seq.Equiv_interpretation_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dc64235162f2dd4d0c93a258e17213f9 @u1)))
    :qid FStar.Seq.Equiv_interpretation_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9))
  :named FStar.Seq.Equiv_interpretation_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Seq.Equiv.eq_of_seq@tok @u0) (Tm_arrow_dc64235162f2dd4d0c93a258e17213f9 @u0))
    :pattern ((FStar.Seq.Equiv.eq_of_seq@tok @u0))
    :qid function_token_typing_FStar.Seq.Equiv.eq_of_seq))
  :named function_token_typing_FStar.Seq.Equiv.eq_of_seq))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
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
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_fb5904c7fade9e6ff06aa16678e3345c
;;; Fact-ids: Name FStar.Seq.Properties.lseq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(23,4-23,38); use=FStar.Seq.Properties.fsti(23,4-23,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u0 @x1 @x2))))
    :qid haseqTm_refine_fb5904c7fade9e6ff06aa16678e3345c))
  :named haseqTm_refine_fb5904c7fade9e6ff06aa16678e3345c))
; kinding_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fsti(29,25-29,50); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_dc64235162f2dd4d0c93a258e17213f9 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_dc64235162f2dd4d0c93a258e17213f9 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9))
  :named kinding_Tm_arrow_dc64235162f2dd4d0c93a258e17213f9))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! ;; def=Prims.fst(645,11-645,24); use=Prims.fst(645,11-645,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
    :qid refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
  :named refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.lseq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(23,4-23,38); use=FStar.Seq.Properties.fsti(23,4-23,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(23,19-23,36); use=FStar.Seq.Properties.fsti(23,19-23,36)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) @x4)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_fb5904c7fade9e6ff06aa16678e3345c))
  :named refinement_interpretation_Tm_refine_fb5904c7fade9e6ff06aa16678e3345c))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.lseq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(23,4-23,38); use=FStar.Seq.Properties.fsti(23,4-23,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_fb5904c7fade9e6ff06aa16678e3345c))
  :named refinement_kinding_Tm_refine_fb5904c7fade9e6ff06aa16678e3345c))
; Name-token correspondence
;;; Fact-ids: Name FStar.Seq.Equiv.eq_of_seq; Namespace FStar.Seq.Equiv
(assert
 (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Seq.Equiv.fst(26,8-26,17); use=FStar.Seq.Equiv.fst(26,8-26,17)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Seq.Equiv.eq_of_seq@tok @u0) @x1) @x2) @x3) @x4)
       (FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (FStar.Seq.Equiv.eq_of_seq@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((FStar.Seq.Equiv.eq_of_seq @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Seq.Equiv.eq_of_seq.1))
    :pattern ((FStar.Seq.Equiv.eq_of_seq@tok @u0))
    :qid token_correspondence_FStar.Seq.Equiv.eq_of_seq))
  :named token_correspondence_FStar.Seq.Equiv.eq_of_seq))
; free var typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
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
(declare-fun uu___183 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.Seq.Equiv.fsti(59,60-59,82)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fsti(59,60-59,82)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(59,60-59,82)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fsti(59,60-59,82)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
    :qid refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
  :named refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; haseq for Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))










; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_8c1c251076ada8c8b9e7621c4602fd73))
  :named @kick_partial_app_8c1c251076ada8c8b9e7621c4602fd73))
; Encoding query formula : (forall (c: Type) (eq: FStar.Algebra.CommMonoid.Equiv.equiv c) (m: Prims.pos).
;     (forall (z: FStar.Seq.Base.seq c).
;         (FStar.Seq.Base.length z >= 0 ==>
;           FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;         (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;             return_val == FStar.Seq.Base.length z ==> m > 0 ==> m >= 0 \/ m > 0)) /\
;     (forall (s1: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (z: FStar.Seq.Base.seq c).
;           (FStar.Seq.Base.length z >= 0 ==>
;             FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;           (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;               return_val == FStar.Seq.Base.length z ==> m > 0 ==> m >= 0 \/ m > 0))) /\
; (forall (c: Type)
;     (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;     (m: Prims.pos)
;     (s1: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m})
;     (s2: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m})
;     (_: Prims.squash (FStar.Seq.Equiv.eq_of_seq eq s1 s2)).
;     (* - Could not prove post-condition *)
;     (FStar.Seq.Base.length s1 == m ==> FStar.Seq.Base.length s1 <> 0) /\
;     (forall (any_result: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;         s1 == any_result ==>
;         (forall (any_result:
;             r:
;             (FStar.Seq.Base.seq c & c)
;               { s1 ==
;                 FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                   (FStar.Pervasives.Native.snd r) }).
;             FStar.Seq.Properties.un_snoc s1 == any_result ==>
;             (forall (return_val:
;                 r:
;                 (FStar.Seq.Base.seq c & c)
;                   { s1 ==
;                     FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                       (FStar.Pervasives.Native.snd r) }).
;                 return_val == FStar.Seq.Properties.un_snoc s1 ==>
;                 FStar.Seq.Properties.un_snoc s1 == return_val ==>
;                 (forall (any_result: c).
;                     FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s1) == any_result ==>
;                     FStar.Seq.Base.length s2 == m ==> FStar.Seq.Base.length s2 <> 0)))) /\
;     (eq.eq (FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s1))
;         (FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s2)) ==>
;       (FStar.Seq.Base.length s1 == m ==> FStar.Seq.Base.length s1 <> 0) /\
;       (forall (any_result: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;           s1 == any_result ==>
;           (forall (any_result:
;               r:
;               (FStar.Seq.Base.seq c & c)
;                 { s1 ==
;                   FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                     (FStar.Pervasives.Native.snd r) }).
;               FStar.Seq.Properties.un_snoc s1 == any_result ==>
;               (forall (return_val:
;                   r:
;                   (FStar.Seq.Base.seq c & c)
;                     { s1 ==
;                       FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                         (FStar.Pervasives.Native.snd r) }).
;                   return_val == FStar.Seq.Properties.un_snoc s1 ==>
;                   FStar.Seq.Properties.un_snoc s1 == return_val ==>
;                   (forall (any_result: FStar.Seq.Base.seq c).
;                       FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s1) == any_result ==>
;                       FStar.Seq.Base.length s2 == m ==> FStar.Seq.Base.length s2 <> 0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Seq.Equiv.eq_of_seq_unsnoc’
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
   ;; def=FStar.Seq.Equiv.fsti(59,0-62,70); use=FStar.Seq.Equiv.fsti(59,0-62,70)
   (and
    ;; def=FStar.Seq.Equiv.fsti(59,0-62,70); use=FStar.Seq.Equiv.fsti(59,0-62,70)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___183))
        (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___183 @x0))
        (HasType @x2 Prims.pos))
       ;; def=FStar.Seq.Equiv.fsti(59,0-62,70); use=FStar.Seq.Equiv.fsti(59,0-62,70)
       (and
        ;; def=FStar.Seq.Equiv.fsti(59,25-62,70); use=FStar.Seq.Equiv.fsti(59,25-62,70)
        (forall ((@x3 Term))
         (! (implies
           (HasType @x3 (FStar.Seq.Base.seq uu___183 @x0))
           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fsti(59,60-59,82)
           (and
            (implies
             ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(59,69-59,77)
             (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x3)) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fsti(59,69-59,77)
             (or
              label_1
              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(59,69-59,77)
              (>=
               (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x3))
               (BoxInt_proj_0 (BoxInt 0)))
              ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fsti(59,69-59,77)
              (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x3)) (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fsti(59,60-59,82)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fsti(59,60-59,82)
                (= @x4 (FStar.Seq.Base.length uu___183 @x0 @x3))
                ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fsti(59,79-59,80)
                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
               ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fsti(59,79-59,80)
               (or
                label_2
                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(59,79-59,80)
                (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fsti(59,79-59,80)
                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
              :qid @query.2))))
          :qid @query.1))
        ;; def=FStar.Seq.Equiv.fsti(59,0-62,70); use=FStar.Seq.Equiv.fsti(59,0-62,70)
        (forall ((@x3 Term))
         (! (implies
           (HasType @x3 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
           ;; def=FStar.Seq.Equiv.fsti(59,25-62,70); use=FStar.Seq.Equiv.fsti(59,25-62,70)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (FStar.Seq.Base.seq uu___183 @x0))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fsti(59,60-59,82)
              (and
               (implies
                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(59,69-59,77)
                (>=
                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x4))
                 (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fsti(59,69-59,77)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(59,69-59,77)
                 (>=
                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x4))
                  (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fsti(59,69-59,77)
                 (>
                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x4))
                  (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fsti(59,60-59,82)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fsti(59,60-59,82)
                   (= @x5 (FStar.Seq.Base.length uu___183 @x0 @x4))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fsti(59,79-59,80)
                   (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fsti(59,79-59,80)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fsti(59,79-59,80)
                   (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fsti(59,79-59,80)
                   (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.5))))
             :qid @query.4)))
          :qid @query.3))))
      :qid @query))
    ;; def=FStar.Seq.Equiv.fsti(59,0-62,70); use=FStar.Seq.Equiv.fsti(59,0-62,70)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x0 (Tm_type uu___183))
        (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___183 @x0))
        (HasType @x2 Prims.pos)
        (HasType @x3 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
        (HasType @x4 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
        (HasType @x5 (Prims.squash (FStar.Seq.Equiv.eq_of_seq uu___183 @x0 @x1 @x3 @x4))))
       ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fsti(61,19-62,69)
       (and
        (implies
         ;; def=FStar.Seq.Equiv.fsti(59,69-59,80); use=FStar.Seq.Equiv.fsti(61,39-61,41)
         (= (FStar.Seq.Base.length uu___183 @x0 @x3) @x2)
         ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(61,39-61,41)
         (or
          label_5
          ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(61,39-61,41)
          (not (= (FStar.Seq.Base.length uu___183 @x0 @x3) (BoxInt 0)))))
        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fsti(61,19-62,69)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
            ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fsti(61,19-62,69)
            (= @x3 @x6))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fsti(61,19-62,69)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
               ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fsti(61,30-61,42)
               (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x7))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fsti(61,19-62,69)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                  (= @x8 (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                  ;; def=FStar.Pervasives.Native.fst(58,9-58,10); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                  (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x8))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 @x0)
                     ;; def=FStar.Seq.Equiv.fsti(61,19-62,69); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                     (=
                      (FStar.Pervasives.Native.snd
                       uu___183
                       uu___183
                       (FStar.Seq.Base.seq uu___183 @x0)
                       @x0
                       (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                      @x9)
                     ;; def=FStar.Seq.Equiv.fsti(59,69-59,80); use=FStar.Seq.Equiv.fsti(61,58-61,60)
                     (= (FStar.Seq.Base.length uu___183 @x0 @x4) @x2))
                    ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(61,58-61,60)
                    (or
                     label_6
                     ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(61,58-61,60)
                     (not (= (FStar.Seq.Base.length uu___183 @x0 @x4) (BoxInt 0)))))
                   :qid @query.10)))
                :qid @query.9)))
             :qid @query.8)))
          :qid @query.7))
        (implies
         ;; def=FStar.Seq.Equiv.fsti(61,19-61,62); use=FStar.Seq.Equiv.fsti(61,19-61,62)
         (Valid
          ;; def=FStar.Seq.Equiv.fsti(61,19-61,62); use=FStar.Seq.Equiv.fsti(61,19-61,62)
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___183) @x0)
             @x1)
            (FStar.Pervasives.Native.snd
             uu___183
             uu___183
             (FStar.Seq.Base.seq uu___183 @x0)
             @x0
             (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3)))
           (FStar.Pervasives.Native.snd
            uu___183
            uu___183
            (FStar.Seq.Base.seq uu___183 @x0)
            @x0
            (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4))))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fsti(61,19-62,69)
         (and
          (implies
           ;; def=FStar.Seq.Equiv.fsti(59,69-59,80); use=FStar.Seq.Equiv.fsti(62,46-62,48)
           (= (FStar.Seq.Base.length uu___183 @x0 @x3) @x2)
           ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(62,46-62,48)
           (or
            label_7
            ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(62,46-62,48)
            (not (= (FStar.Seq.Base.length uu___183 @x0 @x3) (BoxInt 0)))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fsti(61,19-62,69)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
              ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fsti(61,19-62,69)
              (= @x3 @x6))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fsti(61,19-62,69)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                 ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fsti(62,37-62,49)
                 (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x7))
                ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                    ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                    (= @x8 (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                    ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                    (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x8))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (FStar.Seq.Base.seq uu___183 @x0))
                       ;; def=FStar.Seq.Equiv.fsti(29,38-62,50); use=FStar.Seq.Equiv.fsti(61,19-62,69)
                       (=
                        (FStar.Pervasives.Native.fst
                         uu___183
                         uu___183
                         (FStar.Seq.Base.seq uu___183 @x0)
                         @x0
                         (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                        @x9)
                       ;; def=FStar.Seq.Equiv.fsti(59,69-59,80); use=FStar.Seq.Equiv.fsti(62,65-62,67)
                       (= (FStar.Seq.Base.length uu___183 @x0 @x4) @x2))
                      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(62,65-62,67)
                      (or
                       label_8
                       ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fsti(62,65-62,67)
                       (not (= (FStar.Seq.Base.length uu___183 @x0 @x4) (BoxInt 0)))))
                     :qid @query.14)))
                  :qid @query.13)))
               :qid @query.12)))
            :qid @query.11))))))
      :qid @query.6))))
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

; QUERY ID: (FStar.Seq.Equiv.eq_of_seq_unsnoc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___183 () Universe)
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








; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_8c1c251076ada8c8b9e7621c4602fd73))
  :named @kick_partial_app_8c1c251076ada8c8b9e7621c4602fd73))









; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (m: Prims.pos)
;   (s1: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m})
;   (s2: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;   (forall (_: Prims.squash (FStar.Seq.Equiv.eq_of_seq eq s1 s2)).
;       (* - Could not prove post-condition *)
;       (FStar.Seq.Base.length s1 == m ==> FStar.Seq.Base.length s1 <> 0) /\
;       (forall (any_result: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;           s1 == any_result ==>
;           (forall (any_result:
;               r:
;               (FStar.Seq.Base.seq c & c)
;                 { s1 ==
;                   FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                     (FStar.Pervasives.Native.snd r) }).
;               FStar.Seq.Properties.un_snoc s1 == any_result ==>
;               (forall (return_val:
;                   r:
;                   (FStar.Seq.Base.seq c & c)
;                     { s1 ==
;                       FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                         (FStar.Pervasives.Native.snd r) }).
;                   return_val == FStar.Seq.Properties.un_snoc s1 ==>
;                   FStar.Seq.Properties.un_snoc s1 == return_val ==>
;                   (forall (any_result: c).
;                       FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s1) == any_result ==>
;                       FStar.Seq.Base.length s2 == m ==> FStar.Seq.Base.length s2 <> 0)))) /\
;       (eq.eq (FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s1))
;           (FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s2)) ==>
;         (FStar.Seq.Base.length s1 == m ==> FStar.Seq.Base.length s1 <> 0) /\
;         (forall (any_result: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;             s1 == any_result ==>
;             (forall (any_result:
;                 r:
;                 (FStar.Seq.Base.seq c & c)
;                   { s1 ==
;                     FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                       (FStar.Pervasives.Native.snd r) }).
;                 FStar.Seq.Properties.un_snoc s1 == any_result ==>
;                 (forall (return_val:
;                     r:
;                     (FStar.Seq.Base.seq c & c)
;                       { s1 ==
;                         FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                           (FStar.Pervasives.Native.snd r) }).
;                     return_val == FStar.Seq.Properties.un_snoc s1 ==>
;                     FStar.Seq.Properties.un_snoc s1 == return_val ==>
;                     (forall (any_result: FStar.Seq.Base.seq c).
;                         FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s1) == any_result ==>
;                         FStar.Seq.Base.length s2 == m ==> FStar.Seq.Base.length s2 <> 0)))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       FStar.Seq.Equiv.eq_of_seq eq s1 s2 /\
;       (forall (pure_result: Prims.unit).
;           eq.eq (FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s1))
;             (FStar.Pervasives.Native.snd (FStar.Seq.Properties.un_snoc s2)) /\
;           FStar.Seq.Equiv.eq_of_seq eq
;             (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s1))
;             (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s2)) ==>
;           p pure_result) ==>
;       FStar.Seq.Equiv.eq_of_seq eq s1 s2 /\
;       (forall (pure_result: Prims.unit).
;           FStar.Seq.Base.length s1 = FStar.Seq.Base.length s2 /\
;           (forall (i: FStar.IntegerIntervals.under (FStar.Seq.Base.length s1)).
;               eq.eq (FStar.Seq.Base.index s1 i) (FStar.Seq.Base.index s2 i)) ==>
;           (FStar.Seq.Base.length s1 == m ==> FStar.Seq.Base.length s1 <> 0) /\
;           (forall (any_result: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;               s1 == any_result ==>
;               (forall (any_result:
;                   r:
;                   (FStar.Seq.Base.seq c & c)
;                     { s1 ==
;                       FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                         (FStar.Pervasives.Native.snd r) }).
;                   FStar.Seq.Properties.un_snoc s1 == any_result ==>
;                   (forall (return_val:
;                       r:
;                       (FStar.Seq.Base.seq c & c)
;                         { s1 ==
;                           FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                             (FStar.Pervasives.Native.snd r) }).
;                       return_val == FStar.Seq.Properties.un_snoc s1 ==>
;                       FStar.Seq.Properties.un_snoc s1 == return_val ==>
;                       (forall (any_result: FStar.Seq.Base.seq c).
;                           FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s1) ==
;                           any_result ==>
;                           (FStar.Seq.Base.length s2 == m ==> FStar.Seq.Base.length s2 <> 0) /\
;                           (forall (any_result:
;                               z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;                               s2 == any_result ==>
;                               (forall (any_result:
;                                   r:
;                                   (FStar.Seq.Base.seq c & c)
;                                     { s2 ==
;                                       FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                         (FStar.Pervasives.Native.snd r) }).
;                                   FStar.Seq.Properties.un_snoc s2 == any_result ==>
;                                   (forall (return_val:
;                                       r:
;                                       (FStar.Seq.Base.seq c & c)
;                                         { s2 ==
;                                           FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                             (FStar.Pervasives.Native.snd r) }).
;                                       return_val == FStar.Seq.Properties.un_snoc s2 ==>
;                                       FStar.Seq.Properties.un_snoc s2 == return_val ==>
;                                       (forall (any_result: FStar.Seq.Base.seq c).
;                                           FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s2
;                                               ) ==
;                                           any_result ==>
;                                           FStar.Seq.Base.length (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                     s1)) =
;                                           FStar.Seq.Base.length (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                     s2)) /\
;                                           (forall (i:
;                                               FStar.IntegerIntervals.under (FStar.Seq.Base.length (FStar.Pervasives.Native.fst
;                                                         (FStar.Seq.Properties.un_snoc s1)))).
;                                               eq.eq (FStar.Seq.Base.index (FStar.Pervasives.Native.fst
;                                                         (FStar.Seq.Properties.un_snoc s1))
;                                                     i)
;                                                 (FStar.Seq.Base.index (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                             s2))
;                                                     i)) /\
;                                           (forall (pure_result: Prims.unit).
;                                               FStar.Seq.Equiv.eq_of_seq eq
;                                                 (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                         s1))
;                                                 (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                         s2)) ==>
;                                               p pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq_of_seq_unsnoc’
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
       (HasType @x0 (Tm_type uu___183))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___183 @x0))
       (HasType @x2 Prims.pos)
       (HasType @x3 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
       (HasType @x4 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Seq.Equiv.fst(99,2-100,74); use=FStar.Seq.Equiv.fst(99,2-100,74)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (Prims.squash (FStar.Seq.Equiv.eq_of_seq uu___183 @x0 @x1 @x3 @x4)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(99,2-100,74)
          (and
           (implies
            ;; def=FStar.Seq.Equiv.fst(95,46-95,57); use=FStar.Seq.Equiv.fst(99,2-100,74)
            (= (FStar.Seq.Base.length uu___183 @x0 @x3) @x2)
            ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(97,39-97,41)
            (or
             label_1
             ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(99,2-100,74)
             (not (= (FStar.Seq.Base.length uu___183 @x0 @x3) (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
               ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (= @x3 @x6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                  ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(99,2-100,74)
                  (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x7))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fst(99,2-100,74)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fst(99,2-100,74)
                     (= @x8 (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                     ;; def=FStar.Pervasives.Native.fst(58,9-58,10); use=FStar.Seq.Equiv.fst(99,2-100,74)
                     (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x8))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType @x9 @x0)
                        ;; def=FStar.Seq.Equiv.fst(97,19-98,69); use=FStar.Seq.Equiv.fst(99,2-100,74)
                        (=
                         (FStar.Pervasives.Native.snd
                          uu___183
                          uu___183
                          (FStar.Seq.Base.seq uu___183 @x0)
                          @x0
                          (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                         @x9)
                        ;; def=FStar.Seq.Equiv.fst(95,46-95,57); use=FStar.Seq.Equiv.fst(99,2-100,74)
                        (= (FStar.Seq.Base.length uu___183 @x0 @x4) @x2))
                       ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(97,58-97,60)
                       (or
                        label_2
                        ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(99,2-100,74)
                        (not (= (FStar.Seq.Base.length uu___183 @x0 @x4) (BoxInt 0)))))
                      :qid @query.5)))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))
           (implies
            ;; def=FStar.Seq.Equiv.fst(97,19-97,62); use=FStar.Seq.Equiv.fst(99,2-100,74)
            (Valid
             ;; def=FStar.Seq.Equiv.fst(97,19-97,62); use=FStar.Seq.Equiv.fst(99,2-100,74)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___183) @x0)
                @x1)
               (FStar.Pervasives.Native.snd
                uu___183
                uu___183
                (FStar.Seq.Base.seq uu___183 @x0)
                @x0
                (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3)))
              (FStar.Pervasives.Native.snd
               uu___183
               uu___183
               (FStar.Seq.Base.seq uu___183 @x0)
               @x0
               (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4))))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(99,2-100,74)
            (and
             (implies
              ;; def=FStar.Seq.Equiv.fst(95,46-95,57); use=FStar.Seq.Equiv.fst(99,2-100,74)
              (= (FStar.Seq.Base.length uu___183 @x0 @x3) @x2)
              ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(98,46-98,48)
              (or
               label_3
               ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (not (= (FStar.Seq.Base.length uu___183 @x0 @x3) (BoxInt 0)))))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
                 ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
                 (= @x3 @x6))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                    ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(99,2-100,74)
                    (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x7))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fst(99,2-100,74)
                   (forall ((@x8 Term))
                    (! (implies
                      (and
                       (HasType @x8 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                       ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fst(99,2-100,74)
                       (= @x8 (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                       ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Equiv.fst(99,2-100,74)
                       (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x8))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 (FStar.Seq.Base.seq uu___183 @x0))
                          ;; def=FStar.Seq.Equiv.fsti(29,38-29,40); use=FStar.Seq.Equiv.fst(99,2-100,74)
                          (=
                           (FStar.Pervasives.Native.fst
                            uu___183
                            uu___183
                            (FStar.Seq.Base.seq uu___183 @x0)
                            @x0
                            (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                           @x9)
                          ;; def=FStar.Seq.Equiv.fst(95,46-95,57); use=FStar.Seq.Equiv.fst(99,2-100,74)
                          (= (FStar.Seq.Base.length uu___183 @x0 @x4) @x2))
                         ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(98,65-98,67)
                         (or
                          label_4
                          ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(99,2-100,74)
                          (not (= (FStar.Seq.Base.length uu___183 @x0 @x4) (BoxInt 0)))))
                        :qid @query.9)))
                     :qid @query.8)))
                  :qid @query.7)))
               :qid @query.6))))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.Seq.Equiv.fst(96,20-96,38); use=FStar.Seq.Equiv.fst(99,2-100,74)
           (Valid
            ;; def=FStar.Seq.Equiv.fst(96,20-96,38); use=FStar.Seq.Equiv.fst(99,2-100,74)
            (FStar.Seq.Equiv.eq_of_seq uu___183 @x0 @x1 @x3 @x4))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(99,2-100,74)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_5 (HasType @x6 Prims.unit))
               ;; def=FStar.Seq.Equiv.fst(97,19-97,62); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (or
                label_6
                ;; def=FStar.Seq.Equiv.fst(97,19-97,62); use=FStar.Seq.Equiv.fst(99,2-100,74)
                (Valid
                 ;; def=FStar.Seq.Equiv.fst(97,19-97,62); use=FStar.Seq.Equiv.fst(99,2-100,74)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___183) @x0)
                    @x1)
                   (FStar.Pervasives.Native.snd
                    uu___183
                    uu___183
                    (FStar.Seq.Base.seq uu___183 @x0)
                    @x0
                    (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3)))
                  (FStar.Pervasives.Native.snd
                   uu___183
                   uu___183
                   (FStar.Seq.Base.seq uu___183 @x0)
                   @x0
                   (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4)))))
               ;; def=FStar.Seq.Equiv.fst(98,19-98,69); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (or
                label_7
                ;; def=FStar.Seq.Equiv.fst(98,19-98,69); use=FStar.Seq.Equiv.fst(99,2-100,74)
                (Valid
                 ;; def=FStar.Seq.Equiv.fst(98,19-98,69); use=FStar.Seq.Equiv.fst(99,2-100,74)
                 (FStar.Seq.Equiv.eq_of_seq
                  uu___183
                  @x0
                  @x1
                  (FStar.Pervasives.Native.fst
                   uu___183
                   uu___183
                   (FStar.Seq.Base.seq uu___183 @x0)
                   @x0
                   (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                  (FStar.Pervasives.Native.fst
                   uu___183
                   uu___183
                   (FStar.Seq.Base.seq uu___183 @x0)
                   @x0
                   (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(99,2-100,74)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(99,2-100,74)
                (ApplyTT @x5 @x6)))
             :qid @query.11)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Equiv.fst(99,2-99,28)
          (and
           ;; def=FStar.Seq.Equiv.fsti(32,20-32,38); use=FStar.Seq.Equiv.fst(99,2-99,28)
           (or
            label_8
            ;; def=FStar.Seq.Equiv.fsti(32,20-32,38); use=FStar.Seq.Equiv.fst(99,2-99,28)
            (Valid
             ;; def=FStar.Seq.Equiv.fsti(32,20-32,38); use=FStar.Seq.Equiv.fst(99,2-99,28)
             (FStar.Seq.Equiv.eq_of_seq uu___183 @x0 @x1 @x3 @x4)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(99,2-99,28)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.unit)
               ;; def=FStar.Seq.Equiv.fsti(33,19-33,40); use=FStar.Seq.Equiv.fst(99,2-99,28)
               (= (FStar.Seq.Base.length uu___183 @x0 @x3) (FStar.Seq.Base.length uu___183 @x0 @x4))
               ;; def=FStar.Seq.Equiv.fsti(34,19-34,83); use=FStar.Seq.Equiv.fst(99,2-99,28)
               (forall ((@x7 Term))
                (! (implies
                  (HasType
                   @x7
                   (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___183 @x0 @x3)))
                  ;; def=FStar.Seq.Equiv.fsti(34,51-34,82); use=FStar.Seq.Equiv.fst(99,2-99,28)
                  (Valid
                   ;; def=FStar.Seq.Equiv.fsti(34,51-34,82); use=FStar.Seq.Equiv.fst(99,2-99,28)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___183)
                       @x0)
                      @x1)
                     (FStar.Seq.Base.index uu___183 @x0 @x3 @x7))
                    (FStar.Seq.Base.index uu___183 @x0 @x4 @x7))))
                 :qid @query.13)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(99,2-100,74)
              (and
               (implies
                ;; def=FStar.Seq.Equiv.fst(95,46-95,57); use=FStar.Seq.Equiv.fst(100,51-100,53)
                (= (FStar.Seq.Base.length uu___183 @x0 @x3) @x2)
                ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(100,51-100,53)
                (or
                 label_9
                 ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(100,51-100,53)
                 (not (= (FStar.Seq.Base.length uu___183 @x0 @x3) (BoxInt 0)))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
                   ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
                   (= @x3 @x7))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                      ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(100,42-100,54)
                      (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x8))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fst(99,2-100,74)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x3 @x0))
                         ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fst(99,2-100,74)
                         (= @x9 (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                         ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Equiv.fst(99,2-100,74)
                         (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3) @x9))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 (FStar.Seq.Base.seq uu___183 @x0))
                            ;; def=FStar.Seq.Equiv.fsti(36,61-36,63); use=FStar.Seq.Equiv.fst(99,2-100,74)
                            (=
                             (FStar.Pervasives.Native.fst
                              uu___183
                              uu___183
                              (FStar.Seq.Base.seq uu___183 @x0)
                              @x0
                              (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                             @x10))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(99,2-100,74)
                           (and
                            (implies
                             ;; def=FStar.Seq.Equiv.fst(95,46-95,57); use=FStar.Seq.Equiv.fst(100,70-100,72)
                             (= (FStar.Seq.Base.length uu___183 @x0 @x4) @x2)
                             ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(100,70-100,72)
                             (or
                              label_10
                              ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Equiv.fst(100,70-100,72)
                              (not (= (FStar.Seq.Base.length uu___183 @x0 @x4) (BoxInt 0)))))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x11
                                 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
                                ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
                                (= @x4 @x11))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x12
                                    (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x4 @x0))
                                   ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Equiv.fst(100,61-100,73)
                                   (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4) @x12))
                                  ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fst(99,2-100,74)
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x13
                                       (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___183 @x4 @x0))
                                      ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fst(99,2-100,74)
                                      (= @x13 (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4))
                                      ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Equiv.fst(99,2-100,74)
                                      (= (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4) @x13))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Equiv.fst(99,2-100,74)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType @x14 (FStar.Seq.Base.seq uu___183 @x0))
                                         ;; def=FStar.Seq.Equiv.fsti(36,64-36,66); use=FStar.Seq.Equiv.fst(99,2-100,74)
                                         (=
                                          (FStar.Pervasives.Native.fst
                                           uu___183
                                           uu___183
                                           (FStar.Seq.Base.seq uu___183 @x0)
                                           @x0
                                           (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4))
                                          @x14))
                                        ;; def=Prims.fst(409,29-409,97); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                        (and
                                         ;; def=FStar.Seq.Equiv.fsti(37,20-37,43); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                         (or
                                          label_11
                                          ;; def=FStar.Seq.Equiv.fsti(37,20-37,43); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                          (=
                                           (FStar.Seq.Base.length
                                            uu___183
                                            @x0
                                            (FStar.Pervasives.Native.fst
                                             uu___183
                                             uu___183
                                             (FStar.Seq.Base.seq uu___183 @x0)
                                             @x0
                                             (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3)))
                                           (FStar.Seq.Base.length
                                            uu___183
                                            @x0
                                            (FStar.Pervasives.Native.fst
                                             uu___183
                                             uu___183
                                             (FStar.Seq.Base.seq uu___183 @x0)
                                             @x0
                                             (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4)))))
                                         ;; def=FStar.Seq.Equiv.fsti(38,20-38,84); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (HasType
                                             @x15
                                             (FStar.IntegerIntervals.under
                                              (FStar.Seq.Base.length
                                               uu___183
                                               @x0
                                               (FStar.Pervasives.Native.fst
                                                uu___183
                                                uu___183
                                                (FStar.Seq.Base.seq uu___183 @x0)
                                                @x0
                                                (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3)))))
                                            ;; def=FStar.Seq.Equiv.fsti(38,52-38,83); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                            (or
                                             label_12
                                             ;; def=FStar.Seq.Equiv.fsti(38,52-38,83); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                             (Valid
                                              ;; def=FStar.Seq.Equiv.fsti(38,52-38,83); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                   uu___183)
                                                  @x0)
                                                 @x1)
                                                (FStar.Seq.Base.index
                                                 uu___183
                                                 @x0
                                                 (FStar.Pervasives.Native.fst
                                                  uu___183
                                                  uu___183
                                                  (FStar.Seq.Base.seq uu___183 @x0)
                                                  @x0
                                                  (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                                                 @x15))
                                               (FStar.Seq.Base.index
                                                uu___183
                                                @x0
                                                (FStar.Pervasives.Native.fst
                                                 uu___183
                                                 uu___183
                                                 (FStar.Seq.Base.seq uu___183 @x0)
                                                 @x0
                                                 (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4))
                                                @x15)))))
                                           :qid @query.22))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType @x15 Prims.unit)
                                             ;; def=FStar.Seq.Equiv.fsti(39,19-39,37); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                             (Valid
                                              ;; def=FStar.Seq.Equiv.fsti(39,19-39,37); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                              (FStar.Seq.Equiv.eq_of_seq
                                               uu___183
                                               @x0
                                               @x1
                                               (FStar.Pervasives.Native.fst
                                                uu___183
                                                uu___183
                                                (FStar.Seq.Base.seq uu___183 @x0)
                                                @x0
                                                (FStar.Seq.Properties.un_snoc uu___183 @x0 @x3))
                                               (FStar.Pervasives.Native.fst
                                                uu___183
                                                uu___183
                                                (FStar.Seq.Base.seq uu___183 @x0)
                                                @x0
                                                (FStar.Seq.Properties.un_snoc uu___183 @x0 @x4)))))
                                            ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Seq.Equiv.fst(100,2-100,33)
                                             (ApplyTT @x5 @x15)))
                                           :qid @query.23))))
                                       :qid @query.21)))
                                    :qid @query.20)))
                                 :qid @query.19)))
                              :qid @query.18))))
                          :qid @query.17)))
                       :qid @query.16)))
                    :qid @query.15)))
                 :qid @query.14))))
             :qid @query.12))))
         :qid @query.10))))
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

; QUERY ID: (FStar.Seq.Equiv.eq_of_seq_unsnoc, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___183 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
    :qid refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
  :named refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; haseq for Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))


; Encoding query formula : forall (c: Type) (eq: FStar.Algebra.CommMonoid.Equiv.equiv c) (m: Prims.pos).
;   (forall (z: FStar.Seq.Base.seq c).
;       (FStar.Seq.Base.length z >= 0 ==> FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;       (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;           return_val == FStar.Seq.Base.length z ==> m > 0 ==> m >= 0 \/ m > 0)) /\
;   (forall (s1: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z == m}).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (z: FStar.Seq.Base.seq c).
;         (FStar.Seq.Base.length z >= 0 ==>
;           FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;         (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;             return_val == FStar.Seq.Base.length z ==> m > 0 ==> m >= 0 \/ m > 0))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let eq_of_seq_unsnoc’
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
       (HasType @x0 (Tm_type uu___183))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___183 @x0))
       (HasType @x2 Prims.pos))
      (and
       ;; def=FStar.Seq.Equiv.fst(99,2-100,74); use=FStar.Seq.Equiv.fst(99,2-100,74)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (FStar.Seq.Base.seq uu___183 @x0))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(99,2-100,74)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
            (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x3)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fst(95,46-95,54)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
             (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x3)) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
             (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x3)) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fst(99,2-100,74)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (= @x4 (FStar.Seq.Base.length uu___183 @x0 @x3))
               ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fst(95,56-95,57)
              (or
               label_2
               ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
         :qid @query.1))
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___183 @x0 @x2))
          ;; def=FStar.Seq.Equiv.fst(99,2-100,74); use=FStar.Seq.Equiv.fst(99,2-100,74)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (FStar.Seq.Base.seq uu___183 @x0))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Equiv.fst(99,2-100,74)
             (and
              (implies
               ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
               (>=
                (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x4))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fst(95,46-95,54)
               (or
                label_3
                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
                (>=
                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x4))
                 (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
                (>
                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___183 @x0 @x4))
                 (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Equiv.fst(99,2-100,74)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Equiv.fst(99,2-100,74)
                  (= @x5 (FStar.Seq.Base.length uu___183 @x0 @x4))
                  ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
                  (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0))))
                 ;; def=Prims.fst(642,18-645,23); use=FStar.Seq.Equiv.fst(95,56-95,57)
                 (or
                  label_4
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Equiv.fst(99,2-100,74)
                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(645,18-645,23); use=FStar.Seq.Equiv.fst(99,2-100,74)
                  (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                :qid @query.5))))
            :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Seq.Equiv.eq_of_seq_unsnoc, 3)
; STATUS: unsat
