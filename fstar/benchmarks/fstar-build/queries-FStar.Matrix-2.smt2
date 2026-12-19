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
 FStar.Algebra.CommMonoid.Equiv.CM
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@0 (Term) Universe)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@a (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@associativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@commutativity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@congruence (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@eq (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@identity (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@mult (Term) Term)
; Projector
(declare-fun FStar.Algebra.CommMonoid.Equiv.CM_@unit (Term) Term)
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
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok (Universe) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit (Universe Term Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq (Universe Term Term) Term)
(declare-fun FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm (Universe Term Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.cm@tok (Universe) Term)
; Constructor
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv (Universe Term) Term)
; token
(declare-fun FStar.Algebra.CommMonoid.Equiv.equiv@tok (Universe) Term)
(declare-fun FStar.IntegerIntervals.indices_seq (Term) Term)
(declare-fun FStar.IntegerIntervals.interval (Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_condition (Term Term Term) Term)
(declare-fun FStar.IntegerIntervals.interval_type (Term Term) Term)
(declare-fun FStar.IntegerIntervals.under (Term) Term)
(declare-fun FStar.Matrix.foldm (Universe Term Term Term Term Term Term) Term)
(declare-fun FStar.Matrix.get_i (Term Term Term) Term)
(declare-fun FStar.Matrix.get_ij (Term Term Term Term) Term)
(declare-fun FStar.Matrix.get_j (Term Term Term) Term)
(declare-fun FStar.Matrix.ijth (Universe Term Term Term Term Term Term) Term)
(declare-fun FStar.Matrix.init (Universe Term Term Term Term) Term)
(declare-fun FStar.Matrix.matrix (Universe Term Term Term) Term)
(declare-fun FStar.Matrix.matrix_generator (Universe Term Term Term) Term)
(declare-fun FStar.Matrix.matrix_of (Universe Term Term Term Term) Term)
(declare-fun FStar.Matrix.seq_of_matrix (Universe Term Term Term Term) Term)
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
(declare-fun FStar.Seq.Base.init (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.foldm_snoc (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.foldr_snoc (Universe Universe Term Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 FStar.Seq.Properties.foldr_snoc.fuel_instrumented
 (Fuel Universe Universe Term Term Term Term Term)
 Term)
(declare-fun FStar.Seq.Properties.map_seq (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.un_snoc (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Star@tok () Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_07607a90cdec640007c6e8f2e5d63494 (Term) Term)
(declare-fun Tm_abs_c9ff1344e6045730d5ebd5616437488c (Term Term Term Universe Term) Term)
; _: 'a -> _: 'b -> 'b
(declare-fun Tm_arrow_074099188c180d8cce8e7f9a880a4b74 (Term Term Universe Universe) Term)
; x: under n -> under n
(declare-fun Tm_arrow_257a53890f49995b0f689694ec797771 (Term) Term)
; _: under m -> _: under n -> c
(declare-fun Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 (Term Term Term Universe) Term)
; projectee: cm a eq -> _: a -> _: a -> a
(declare-fun Tm_arrow_456e04671393f4983d978fcadc5ce3e4 (Universe) Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: 'a -> 'b
(declare-fun Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c (Term Term Universe Universe) Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult unit x) x)
(declare-fun Tm_arrow_6c5500042885b9cc1eced46408a1056f (Term Universe Term Term Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures eq x x)
(declare-fun Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 (Term Term Universe) Term)
; i: Prims.nat{i < len} -> a
(declare-fun Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 (Term Term Universe) Term)
; x: a -> y: a -> z: a -> w: a   -> FStar.Pervasives.Lemma (requires eq.eq x z /\ eq.eq y w) (ensures eq.eq (mult x y) (mult z w))
(declare-fun Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 (Universe Term Term Term) Term)
; x: a -> y: a -> z: a   -> FStar.Pervasives.Lemma (ensures eq.eq (mult (mult x y) z) (mult x (mult y z)))
(declare-fun Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 (Term Universe Term Term) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (requires eq x y) (ensures eq y x)
(declare-fun Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd (Term Term Universe) Term)
; ij: under (m * n) -> c
(declare-fun Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d (Term Term Term Universe) Term)
; x: a -> y: a -> z: a -> FStar.Pervasives.Lemma (requires eq x y /\ eq y z) (ensures eq x z)
(declare-fun Tm_arrow_c50dacffbddc8b7e8983e24975dde472 (Term Term Universe) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; x: a -> y: a -> FStar.Pervasives.Lemma (ensures eq.eq (mult x y) (mult y x))
(declare-fun Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf (Term Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; projectee: equiv a -> _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_fab84e6afc892ca93c78ca3949230b64 (Universe) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_079809d6a4568acb4adbe11585a669ef (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_08c147be678c982b4c352f75d8eec630 (Term Term Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_17d6a0887ae9558c86dba7da9cd58343 (Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_427dfeb6a3d9b68cc7798a759cd6675a (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_54dbd50028a232789dd68ce8ea833f14 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5d9696350a157477e21b91be2606dfff (Universe Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun
 Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db
 (Universe Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
(declare-fun Tm_refine_97ae7a69cd5f02d44d6644f169486ebb (Term Term) Term)
(declare-fun Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_9a97b1e6b8592dc7d674835070a48bbc (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b372a24d89856fd2323cc7a66e574377 (Universe Term Term) Term)
(declare-fun Tm_refine_b85d2a162d78f833de0a4223b666960d (Term Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_c5494133ebeeaeb6939645c40bf85e62 (Universe Term Term Term) Term)
(declare-fun
 Tm_refine_d70b7477cee9e214d3da094d85921d96
 (Universe Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun
 Tm_refine_ed6514ea2e57229a44a63744c80130cd
 (Universe Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 (Term Term) Term)
; Discriminator definition
(define-fun is-FStar.Algebra.CommMonoid.Equiv.CM ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 189)
  (=
   __@x0
   (FStar.Algebra.CommMonoid.Equiv.CM
    (FStar.Algebra.CommMonoid.Equiv.CM_@0 __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@a __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@eq __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@unit __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@mult __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@identity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@associativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity __@x0)
    (FStar.Algebra.CommMonoid.Equiv.CM_@congruence __@x0)))))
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
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented MaxFuel @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Seq.Properties.foldr_snoc.fuel_instrumented ZFuel @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_multiply_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Star@tok))
  :named @kick_partial_app_1dfe2940aab437e3a51b0ac4a69b8081))
; kick_partial_app
;;; Fact-ids: Name FStar.Matrix.matrix_fold_equals_fold_of_seq; Namespace FStar.Matrix
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_8e35ce0efd35a16db1cbb5fa4dec9031))
  :named @kick_partial_app_8e35ce0efd35a16db1cbb5fa4dec9031))
; kick_partial_app
;;; Fact-ids: Name FStar.Seq.Permutation.func_sum; Namespace FStar.Seq.Permutation
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
      @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_de09ab49b083cf04933b4249bf4b94c7))
  :named @kick_partial_app_de09ab49b083cf04933b4249bf4b94c7))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_plus_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
          (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u1)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 @x1)
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u2 @x3 @x4 @x5)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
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
; interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x5)
            @x7))
          ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
          (Valid
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
           (ApplyTT
            (ApplyTT
             (ApplyTT
              (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u1) @x2)
              @x3)
             @x6)
            @x8))
          (HasType @x5 @x2)
          (HasType @x6 @x2)
          (HasType @x7 @x2)
          (HasType @x8 @x2))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8)
          (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u1 @x2 @x3 @x5 @x7 @x6 @x8 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7) @x8))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x2) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.3))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x2) (HasType @x6 @x2) (HasType @x7 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1) (HasType @x7 @x1))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7)
          (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x1 @x3 @x4 @x5 @x6 @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x5) @x6) @x7))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.2))
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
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
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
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
; interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4))
     (and
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x1))
         (HasType
          (ApplyTT (ApplyTT @x0 @x5) @x6)
          (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.1))
      (IsTotFun @x0)
      ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid
         FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u2 @x3 @x4)))
    :qid FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named FStar.Algebra.CommMonoid.Equiv_interpretation_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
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
; interpretation_Tm_arrow_257a53890f49995b0f689694ec797771
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,34-84,41); use=FStar.IntegerIntervals.fst(84,19-84,41)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_257a53890f49995b0f689694ec797771 @x1))
     (and
      ;; def=FStar.IntegerIntervals.fst(84,34-84,41); use=FStar.IntegerIntervals.fst(84,19-84,41)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.IntegerIntervals.under @x1))
         (HasType (ApplyTT @x0 @x2) (FStar.IntegerIntervals.under @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.IntegerIntervals_interpretation_Tm_arrow_257a53890f49995b0f689694ec797771.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_257a53890f49995b0f689694ec797771 @x1)))
    :qid FStar.IntegerIntervals_interpretation_Tm_arrow_257a53890f49995b0f689694ec797771))
  :named FStar.IntegerIntervals_interpretation_Tm_arrow_257a53890f49995b0f689694ec797771))
; interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and (HasType @x5 @x1) (HasType @x6 @x2))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4))
     (and
      ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 @x1) (HasType (ApplyTT @x0 @x5) @x2))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x1 @x2 @u3 @u4)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.IntegerIntervals.under @x1))
          (HasType @x6 (FStar.IntegerIntervals.under @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) @x3))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12.1))
      (IsTotFun @x0)
      ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
      (forall ((@x5 Term))
       (! (implies (HasType @x5 (FStar.IntegerIntervals.under @x1)) (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x1 @x2 @x3 @u4)))
    :qid FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
  :named FStar.Matrix_interpretation_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
; interpretation_Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d
;;; Fact-ids: Name FStar.Matrix.init; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(54,26-54,37); use=FStar.Matrix.fst(73,54-76,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d @x1 @x2 @x3 @u4))
     (and
      ;; def=FStar.Matrix.fsti(54,26-54,37); use=FStar.Matrix.fst(73,54-76,40)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.IntegerIntervals.under (Prims.op_Star @x1 @x2)))
         (HasType (ApplyTT @x0 @x5) @x3))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Matrix_interpretation_Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d @x1 @x2 @x3 @u4)))
    :qid FStar.Matrix_interpretation_Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d))
  :named FStar.Matrix_interpretation_Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d))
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
; Assumption: FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term) (@x2 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
        (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
         (! (implies
           (and
            (HasType @x3 @x1)
            (HasType @x4 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))
            (HasType @x5 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3))
            (HasType @x6 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4))
            (HasType @x7 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4))
            (HasType @x8 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))
           (and
            (Valid (Prims.hasEq @u0 @x1))
            (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x1 @u0 @x2 @x4 @x3)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x1 @u0 @x2 @x4)))
            (Valid (Prims.hasEq @u0 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x4)))))
          :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.2)))
       (Valid (Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))))
      :pattern ((Prims.hasEq @u0 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
      :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq.1))
    :qid assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
  :named assumption_FStar.Algebra.CommMonoid.Equiv.cm__uu___haseq))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     189
     (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.CM))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 168 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
  :named constructor_distinct_FStar.Algebra.CommMonoid.Equiv.cm))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x10))
      (HasTypeFuel @u0 @x4 @x10)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x10 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x10 @u1 @x11 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x10 @u1 @x11 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x10 @x11 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
  :named data_elim_FStar.Algebra.CommMonoid.Equiv.CM))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Algebra.CommMonoid.Equiv.equiv @u1 @x2))
      (HasTypeFuel @u0 @x4 @x2)
      (HasTypeFuel @u0 @x5 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x2 @u1))
      (HasTypeFuel @u0 @x6 (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x2 @u1 @x3 @x5 @x4))
      (HasTypeFuel @u0 @x7 (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x8 (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x2 @u1 @x3 @x5))
      (HasTypeFuel @u0 @x9 (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u1 @x2 @x3 @x5)))
     (HasTypeFuel
      @u0
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x2 @x3)))
    :qid data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
  :named data_typing_intro_FStar.Algebra.CommMonoid.Equiv.CM@tok))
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
; Equation for FStar.IntegerIntervals.indices_seq
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(79,4-79,15); use=FStar.IntegerIntervals.fst(79,4-79,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.IntegerIntervals.indices_seq @x0)
     (FStar.Seq.Base.init
      U_zero
      (FStar.IntegerIntervals.under @x0)
      @x0
      (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0)))
    :pattern ((FStar.IntegerIntervals.indices_seq @x0))
    :qid equation_FStar.IntegerIntervals.indices_seq))
  :named equation_FStar.IntegerIntervals.indices_seq))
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
; Equation for FStar.Matrix.foldm
;;; Fact-ids: Name FStar.Matrix.foldm; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(62,4-62,9); use=FStar.Matrix.fst(62,4-62,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x5 @x6))
    :pattern ((FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Matrix.foldm))
  :named equation_FStar.Matrix.foldm))
; Equation for FStar.Matrix.get_i
;;; Fact-ids: Name FStar.Matrix.get_i; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(54,4-54,9); use=FStar.Matrix.fsti(54,4-54,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Matrix.get_i @x0 @x1 @x2) (Prims.op_Division @x2 @x1))
    :pattern ((FStar.Matrix.get_i @x0 @x1 @x2))
    :qid equation_FStar.Matrix.get_i))
  :named equation_FStar.Matrix.get_i))
; Equation for FStar.Matrix.get_ij
;;; Fact-ids: Name FStar.Matrix.get_ij; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(49,4-49,10); use=FStar.Matrix.fsti(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Matrix.get_ij @x0 @x1 @x2 @x3) (Prims.op_Addition (Prims.op_Star @x2 @x1) @x3))
    :pattern ((FStar.Matrix.get_ij @x0 @x1 @x2 @x3))
    :qid equation_FStar.Matrix.get_ij))
  :named equation_FStar.Matrix.get_ij))
; Equation for FStar.Matrix.get_j
;;; Fact-ids: Name FStar.Matrix.get_j; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(55,4-55,9); use=FStar.Matrix.fsti(55,4-55,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Matrix.get_j @x0 @x1 @x2) (Prims.op_Modulus @x2 @x1))
    :pattern ((FStar.Matrix.get_j @x0 @x1 @x2))
    :qid equation_FStar.Matrix.get_j))
  :named equation_FStar.Matrix.get_j))
; Equation for FStar.Matrix.ijth
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(55,4-55,8); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (FStar.Seq.Base.index @u0 @x1 @x4 (FStar.Matrix.get_ij @x2 @x3 @x5 @x6)))
    :pattern ((FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_FStar.Matrix.ijth))
  :named equation_FStar.Matrix.ijth))
; Equation for FStar.Matrix.init
;;; Fact-ids: Name FStar.Matrix.init; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(73,4-73,8); use=FStar.Matrix.fst(73,4-73,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Matrix.init @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Properties.map_seq
      U_zero
      @u0
      (FStar.IntegerIntervals.under (Prims.op_Star @x2 @x3))
      @x1
      (Tm_abs_c9ff1344e6045730d5ebd5616437488c @x2 @x3 @x1 @u0 @x4)
      (FStar.IntegerIntervals.indices_seq (Prims.op_Star @x2 @x3))))
    :pattern ((FStar.Matrix.init @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Matrix.init))
  :named equation_FStar.Matrix.init))
; Equation for FStar.Matrix.matrix
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,5-51,11); use=FStar.Matrix.fst(51,5-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Matrix.matrix @u0 @x1 @x2 @x3)
     (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3))
    :pattern ((FStar.Matrix.matrix @u0 @x1 @x2 @x3))
    :qid equation_FStar.Matrix.matrix))
  :named equation_FStar.Matrix.matrix))
; Equation for FStar.Matrix.matrix_generator
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,5-37,21); use=FStar.Matrix.fsti(37,5-37,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3)
     (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x2 @x3 @x1 @u0))
    :pattern ((FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3))
    :qid equation_FStar.Matrix.matrix_generator))
  :named equation_FStar.Matrix.matrix_generator))
; Equation for FStar.Matrix.matrix_of
;;; Fact-ids: Name FStar.Matrix.matrix_of; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(110,5-110,14); use=FStar.Matrix.fsti(110,5-110,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Matrix.matrix_of @u0 @x1 @x2 @x3 @x4)
     (Tm_refine_54dbd50028a232789dd68ce8ea833f14 @u0 @x2 @x3 @x1 @x4))
    :pattern ((FStar.Matrix.matrix_of @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Matrix.matrix_of))
  :named equation_FStar.Matrix.matrix_of))
; Equation for FStar.Matrix.seq_of_matrix
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(53,4-53,17); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4) @x4)
    :pattern ((FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Matrix.seq_of_matrix))
  :named equation_FStar.Matrix.seq_of_matrix))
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
; Equation for FStar.Seq.Permutation.foldm_snoc
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4)
     (FStar.Seq.Properties.foldr_snoc
      @u0
      @u0
      @x1
      @x1
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      @x4
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Seq.Permutation.foldm_snoc))
  :named equation_FStar.Seq.Permutation.foldm_snoc))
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
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
; Equation for fuel-instrumented recursive function: FStar.Seq.Properties.foldr_snoc
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (=
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      (let ((@lb8 (Prims.op_Equality Prims.int (FStar.Seq.Base.length @u2 @x4 @x6) (BoxInt 0))))
       (ite
        (= @lb8 (BoxBool true))
        @x7
        (let ((@lb9 (FStar.Seq.Properties.un_snoc @u2 @x4 @x6)))
         (ApplyTT
          (ApplyTT @x5 (FStar.Pervasives.Native.Mktuple2_@_2 @lb9))
          (FStar.Seq.Properties.foldr_snoc.fuel_instrumented
           @u0
           @u1
           @u2
           @x3
           @x4
           @x5
           (FStar.Pervasives.Native.Mktuple2_@_1 @lb9)
           @x7)))))))
    :weight 0
    :pattern
     ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented (SFuel @u0) @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named equation_with_fuel_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (forall ((@u0 Universe))
   (! (= 169 (Term_constr_id (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
    :qid fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named fresh_token_FStar.Algebra.CommMonoid.Equiv.cm@tok))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4))
     (and
      (is-FStar.Algebra.CommMonoid.Equiv.CM @x1)
      (= @u2 (FStar.Algebra.CommMonoid.Equiv.CM_@0 @x1))
      (= @x3 (FStar.Algebra.CommMonoid.Equiv.CM_@a @x1))
      (= @x4 (FStar.Algebra.CommMonoid.Equiv.CM_@eq @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Algebra.CommMonoid.Equiv.cm @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
  :named fuel_guarded_inversion_FStar.Algebra.CommMonoid.Equiv.cm))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0)
     (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named function_token_typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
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
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Prims.op_Star@tok Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
     ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
     (forall ((@x1 Term) (@x2 Term))
      (! (= (ApplyTT (ApplyTT Prims.op_Star@tok @x1) @x2) (Prims.op_Star @x1 @x2))
       :pattern ((Prims.op_Star @x1 @x2))
       :qid function_token_typing_Prims.op_Star.1)))
    :pattern ((ApplyTT @x0 Prims.op_Star@tok))
    :qid function_token_typing_Prims.op_Star))
  :named function_token_typing_Prims.op_Star))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_079809d6a4568acb4adbe11585a669ef
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
  :named haseqTm_refine_079809d6a4568acb4adbe11585a669ef))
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
; haseq for Tm_refine_17d6a0887ae9558c86dba7da9cd58343
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(80,4-83,6); use=FStar.IntegerIntervals.fst(80,4-83,6)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_17d6a0887ae9558c86dba7da9cd58343 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero (FStar.IntegerIntervals.under @x0)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_17d6a0887ae9558c86dba7da9cd58343 @x0))))
    :qid haseqTm_refine_17d6a0887ae9558c86dba7da9cd58343))
  :named haseqTm_refine_17d6a0887ae9558c86dba7da9cd58343))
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
; haseq for Tm_refine_54dbd50028a232789dd68ce8ea833f14
;;; Fact-ids: Name FStar.Matrix.matrix_of; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(110,63-113,1); use=FStar.Matrix.fsti(110,63-113,1)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_54dbd50028a232789dd68ce8ea833f14 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Matrix.matrix @u0 @x3 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_54dbd50028a232789dd68ce8ea833f14 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_54dbd50028a232789dd68ce8ea833f14))
  :named haseqTm_refine_54dbd50028a232789dd68ce8ea833f14))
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
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(100,2-100,58); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
  :named haseqTm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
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
; haseq for Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named haseqTm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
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
; haseq for Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(93,2-96,4); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
  :named haseqTm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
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
; haseq for Tm_refine_c5494133ebeeaeb6939645c40bf85e62
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,20-51,52); use=FStar.Matrix.fst(51,20-51,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_c5494133ebeeaeb6939645c40bf85e62))
  :named haseqTm_refine_c5494133ebeeaeb6939645c40bf85e62))
; haseq for Tm_refine_d70b7477cee9e214d3da094d85921d96
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
  :named haseqTm_refine_d70b7477cee9e214d3da094d85921d96))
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
; haseq for Tm_refine_ed6514ea2e57229a44a63744c80130cd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named haseqTm_refine_ed6514ea2e57229a44a63744c80130cd))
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
; interpretation_Tm_abs_07607a90cdec640007c6e8f2e5d63494
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,32-84,33); use=FStar.IntegerIntervals.fst(84,46-84,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x1) @x0) @x0)
    :pattern ((ApplyTT (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x1) @x0))
    :qid interpretation_Tm_abs_07607a90cdec640007c6e8f2e5d63494))
  :named interpretation_Tm_abs_07607a90cdec640007c6e8f2e5d63494))
; interpretation_Tm_abs_c9ff1344e6045730d5ebd5616437488c
;;; Fact-ids: Name FStar.Matrix.init; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(76,24-76,63); use=FStar.Matrix.fst(76,24-76,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_c9ff1344e6045730d5ebd5616437488c @x1 @x2 @x3 @u4 @x5) @x0)
     (ApplyTT (ApplyTT @x5 (FStar.Matrix.get_i @x1 @x2 @x0)) (FStar.Matrix.get_j @x1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_c9ff1344e6045730d5ebd5616437488c @x1 @x2 @x3 @u4 @x5) @x0))
    :qid interpretation_Tm_abs_c9ff1344e6045730d5ebd5616437488c))
  :named interpretation_Tm_abs_c9ff1344e6045730d5ebd5616437488c))
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (and
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm@tok @u0))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :pattern ((ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.1))
   ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1)))
      (HasType (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
     :qid kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok.2)))
  :named kinding_FStar.Algebra.CommMonoid.Equiv.cm@tok))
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
; kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74
;;; Fact-ids: Name FStar.List.Tot.Base.fold_right; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(195,19-195,20); use=FStar.List.Tot.Base.fst(195,19-195,20)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
  :named kinding_Tm_arrow_074099188c180d8cce8e7f9a880a4b74))
; kinding_Tm_arrow_257a53890f49995b0f689694ec797771
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,34-84,41); use=FStar.IntegerIntervals.fst(84,19-84,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_257a53890f49995b0f689694ec797771 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_257a53890f49995b0f689694ec797771 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_257a53890f49995b0f689694ec797771))
  :named kinding_Tm_arrow_257a53890f49995b0f689694ec797771))
; kinding_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,22-37,55); use=FStar.Matrix.fsti(37,37-37,60)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_40916f69cbb43d885c4b9d96f6954d12 @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
  :named kinding_Tm_arrow_40916f69cbb43d885c4b9d96f6954d12))
; kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(49,9-50,6)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_456e04671393f4983d978fcadc5ce3e4 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
  :named kinding_Tm_arrow_456e04671393f4983d978fcadc5ce3e4))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c
;;; Fact-ids: Name FStar.List.Tot.Base.map; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(151,12-151,13); use=FStar.List.Tot.Base.fst(151,12-151,13)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2)))
    :pattern
     ((HasType (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x0 @x1 @u2 @u3) (Tm_type (U_max @u3 @u2))))
    :qid kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
  :named kinding_Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c))
; kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,18-53,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_6c5500042885b9cc1eced46408a1056f @x0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
  :named kinding_Tm_arrow_6c5500042885b9cc1eced46408a1056f))
; kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-23,40); use=FStar.Algebra.CommMonoid.Equiv.fst(23,19-23,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d1d34f39847bb08991d0c820d8b4257 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
  :named kinding_Tm_arrow_6d1d34f39847bb08991d0c820d8b4257))
; kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
;;; Fact-ids: Name FStar.Seq.Base.init_aux; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(36,23-36,86); use=FStar.Seq.Base.fsti(36,69-36,95)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
  :named kinding_Tm_arrow_6d76c8e4fc59503348e55fc915188ea1))
; kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,18-57,143)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_8979d1416f9c75020b0a5911a0a455c2 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
  :named kinding_Tm_arrow_8979d1416f9c75020b0a5911a0a455c2))
; kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(54,23-55,87)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59 @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
  :named kinding_Tm_arrow_931cb885ccd6848ab0aec8dbb06c3e59))
; kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-24,76); use=FStar.Algebra.CommMonoid.Equiv.fst(24,16-24,76)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
  :named kinding_Tm_arrow_a62f355b7a994253b6273abdfd9d4bbd))
; kinding_Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d
;;; Fact-ids: Name FStar.Matrix.init; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(54,26-54,37); use=FStar.Matrix.fst(73,54-76,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (HasType (Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d @x0 @x1 @x2 @u3) (Tm_type @u3))
    :pattern ((HasType (Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d @x0 @x1 @x2 @u3) (Tm_type @u3)))
    :qid kinding_Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d))
  :named kinding_Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d))
; kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-25,99); use=FStar.Algebra.CommMonoid.Equiv.fst(25,20-25,99)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_c50dacffbddc8b7e8983e24975dde472 @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
  :named kinding_Tm_arrow_c50dacffbddc8b7e8983e24975dde472))
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-49,10); use=FStar.Algebra.CommMonoid.Equiv.fst(52,10-52,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.equiv; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.EQ; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(20,12-22,22); use=FStar.Algebra.CommMonoid.Equiv.fst(22,8-22,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,9-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,21-56,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf @x0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
  :named kinding_Tm_arrow_ee6bd0edaa5e9d469aee75abac4f75cf))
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
; Lemma: FStar.Matrix.matrix_fold_equals_fold_of_seq
;;; Fact-ids: Name FStar.Matrix.matrix_fold_equals_fold_of_seq; Namespace FStar.Matrix
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 Prims.pos)
      (HasType @x4 Prims.pos)
      (HasType @x5 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x6 (FStar.Matrix.matrix @u0 @x1 @x3 @x4)))
     ;; def=FStar.Matrix.fsti(121,20-121,75); use=FStar.Matrix.fst(64,4-64,34)
     (Valid
      ;; def=FStar.Matrix.fsti(121,20-121,75); use=FStar.Matrix.fst(64,4-64,34)
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2)
        (FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
       (FStar.Seq.Permutation.foldm_snoc
        @u0
        @x1
        @x2
        @x5
        (FStar.Matrix.seq_of_matrix @u0 @x1 @x3 @x4 @x6)))))
    :pattern ((FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid lemma_FStar.Matrix.matrix_fold_equals_fold_of_seq))
  :named lemma_FStar.Matrix.matrix_fold_equals_fold_of_seq))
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
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Division @x0 @x1) (BoxInt (div (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid primitive_Prims.op_Division))
  :named primitive_Prims.op_Division))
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
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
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
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (IsTotFun Prims.op_Star@tok) :named primitive_tot_fun_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term))
   (! (IsTotFun (ApplyTT Prims.op_Star@tok @x0))
    :pattern ((ApplyTT Prims.op_Star@tok @x0))
    :qid primitive_tot_fun_Prims.op_Star.1))
  :named primitive_tot_fun_Prims.op_Star.1))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projector equation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3)
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit @x3))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named proj_equation_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@0
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@a
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x1)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@associativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@associativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@commutativity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@commutativity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@congruence
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@congruence))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@eq
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x2)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@eq))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@identity
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@identity))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@mult
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@mult))
; Projection inverse
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.CM_@unit
      (FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Algebra.CommMonoid.Equiv.CM @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
  :named projection_inverse_FStar.Algebra.CommMonoid.Equiv.CM_@unit))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,29-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,28)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_079809d6a4568acb4adbe11585a669ef @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_interpretation_Tm_refine_079809d6a4568acb4adbe11585a669ef))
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
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(80,4-83,6); use=FStar.IntegerIntervals.fst(80,4-83,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_17d6a0887ae9558c86dba7da9cd58343 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero (FStar.IntegerIntervals.under @x2)))
      ;; def=FStar.IntegerIntervals.fst(81,7-81,34); use=FStar.IntegerIntervals.fst(81,7-81,34)
      (= (FStar.Seq.Base.length U_zero (FStar.IntegerIntervals.under @x2) @x1) @x2)
      ;; def=FStar.IntegerIntervals.fst(82,7-82,58); use=FStar.IntegerIntervals.fst(82,7-82,58)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.IntegerIntervals.under @x2))
         ;; def=FStar.IntegerIntervals.fst(82,29-82,57); use=FStar.IntegerIntervals.fst(82,29-82,57)
         (= (FStar.Seq.Base.index U_zero (FStar.IntegerIntervals.under @x2) @x1 @x3) @x3))
        :qid refinement_interpretation_Tm_refine_17d6a0887ae9558c86dba7da9cd58343.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_17d6a0887ae9558c86dba7da9cd58343 @x2)))
    :qid refinement_interpretation_Tm_refine_17d6a0887ae9558c86dba7da9cd58343))
  :named refinement_interpretation_Tm_refine_17d6a0887ae9558c86dba7da9cd58343))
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
;;; Fact-ids: Name FStar.Matrix.matrix_of; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(110,63-113,1); use=FStar.Matrix.fsti(110,63-113,1)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_54dbd50028a232789dd68ce8ea833f14 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Matrix.matrix @u2 @x5 @x3 @x4))
      ;; def=FStar.Matrix.fsti(111,2-111,59); use=FStar.Matrix.fsti(111,2-111,59)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x7 (FStar.IntegerIntervals.under @x3))
          (HasType @x8 (FStar.IntegerIntervals.under @x4)))
         ;; def=FStar.Matrix.fsti(111,37-111,58); use=FStar.Matrix.fsti(111,37-111,58)
         (= (FStar.Matrix.ijth @u2 @x5 @x3 @x4 @x1 @x7 @x8) (ApplyTT (ApplyTT @x6 @x7) @x8)))
        :qid refinement_interpretation_Tm_refine_54dbd50028a232789dd68ce8ea833f14.1))
      ;; def=FStar.Matrix.fsti(112,2-112,100); use=FStar.Matrix.fsti(112,2-112,100)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (FStar.IntegerIntervals.under (Prims.op_Star @x3 @x4)))
         ;; def=FStar.Matrix.fsti(112,29-112,99); use=FStar.Matrix.fsti(112,29-112,99)
         (=
          (FStar.Seq.Base.index @u2 @x5 (FStar.Matrix.seq_of_matrix @u2 @x5 @x3 @x4 @x1) @x7)
          (ApplyTT (ApplyTT @x6 (FStar.Matrix.get_i @x3 @x4 @x7)) (FStar.Matrix.get_j @x3 @x4 @x7))))
        :qid refinement_interpretation_Tm_refine_54dbd50028a232789dd68ce8ea833f14.2))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_54dbd50028a232789dd68ce8ea833f14 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_54dbd50028a232789dd68ce8ea833f14))
  :named refinement_interpretation_Tm_refine_54dbd50028a232789dd68ce8ea833f14))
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
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(100,2-100,58); use=FStar.Matrix.fst(55,4-55,8)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.Matrix.fsti(100,7-100,56); use=FStar.Matrix.fst(55,4-55,8)
      (=
       @x1
       (FStar.Seq.Base.index
        @u2
        @x3
        (FStar.Matrix.seq_of_matrix @u2 @x3 @x4 @x5 @x6)
        (FStar.Matrix.get_ij @x4 @x5 @x7 @x8)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
  :named refinement_interpretation_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,39-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,38)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 @x6) @x7))
             (ApplyTT (ApplyTT @x5 @x7) @x6))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_interpretation_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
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
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(93,2-96,4); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Matrix.fsti(94,4-94,19); use=FStar.Matrix.fst(53,4-53,17)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (Prims.op_Star @x4 @x5))
      ;; def=FStar.Matrix.fsti(95,4-95,102); use=FStar.Matrix.fst(53,4-53,17)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.IntegerIntervals.under (Prims.op_Star @x4 @x5)))
         ;; def=FStar.Matrix.fsti(95,31-95,101); use=FStar.Matrix.fst(53,4-53,17)
         (=
          (FStar.Seq.Base.index @u2 @x3 @x1 @x6)
          (FStar.Seq.Base.index
           @u2
           @x3
           @x1
           (FStar.Matrix.get_ij
            @x4
            @x5
            (FStar.Matrix.get_i @x4 @x5 @x6)
            (FStar.Matrix.get_j @x4 @x5 @x6)))))
        :qid refinement_interpretation_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
  :named refinement_interpretation_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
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
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,20-51,52); use=FStar.Matrix.fst(51,20-51,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Matrix.fst(51,33-51,50); use=FStar.Matrix.fst(51,33-51,50)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (Prims.op_Star @x4 @x5))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
  :named refinement_interpretation_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
; refinement_interpretation
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 Prims.unit)
           ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
           (Valid
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,28-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,27)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
               @x4)
              (ApplyTT (ApplyTT @x5 (ApplyTT (ApplyTT @x5 @x6) @x7)) @x8))
             (ApplyTT (ApplyTT @x5 @x6) (ApplyTT (ApplyTT @x5 @x7) @x8)))))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
           (= @x9 @x1)))
         :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_interpretation_Tm_refine_d70b7477cee9e214d3da094d85921d96))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Fuel)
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
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
       (and
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,61-57,76); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x5)
          @x6))
        ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (Valid
         ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,80-57,95); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3) @x4)
           @x7)
          @x8))
        ;; def=Prims.fst(409,36-409,97); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
        (forall ((@x10 Term))
         (! (implies
           (and
            (HasType @x10 Prims.unit)
            ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
            (Valid
             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,107-57,142); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,49)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u2) @x3)
                @x4)
               (ApplyTT (ApplyTT @x9 @x5) @x7))
              (ApplyTT (ApplyTT @x9 @x6) @x8))))
           ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
           (not
            ;; def=Prims.fst(588,86-588,93); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
            (= @x10 @x1)))
          :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd.1))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_interpretation_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60); use=FStar.Algebra.CommMonoid.Equiv.fst(53,23-53,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_079809d6a4568acb4adbe11585a669ef @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
  :named refinement_kinding_Tm_refine_079809d6a4568acb4adbe11585a669ef))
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
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(80,4-83,6); use=FStar.IntegerIntervals.fst(80,4-83,6)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_17d6a0887ae9558c86dba7da9cd58343 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_17d6a0887ae9558c86dba7da9cd58343 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_17d6a0887ae9558c86dba7da9cd58343))
  :named refinement_kinding_Tm_refine_17d6a0887ae9558c86dba7da9cd58343))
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
;;; Fact-ids: Name FStar.Matrix.matrix_of; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(110,63-113,1); use=FStar.Matrix.fsti(110,63-113,1)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_54dbd50028a232789dd68ce8ea833f14 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_54dbd50028a232789dd68ce8ea833f14 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_54dbd50028a232789dd68ce8ea833f14))
  :named refinement_kinding_Tm_refine_54dbd50028a232789dd68ce8ea833f14))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(100,2-100,58); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
  :named refinement_kinding_Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78); use=FStar.Algebra.CommMonoid.Equiv.fst(56,33-56,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
  :named refinement_kinding_Tm_refine_98bfb9c4a1d28a0a144569c7964ea8df))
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
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(93,2-96,4); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
  :named refinement_kinding_Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0))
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
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,20-51,52); use=FStar.Matrix.fst(51,20-51,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c5494133ebeeaeb6939645c40bf85e62 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
  :named refinement_kinding_Tm_refine_c5494133ebeeaeb6939645c40bf85e62))
; refinement kinding
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87); use=FStar.Algebra.CommMonoid.Equiv.fst(55,22-55,87)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_d70b7477cee9e214d3da094d85921d96 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
  :named refinement_kinding_Tm_refine_d70b7477cee9e214d3da094d85921d96))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143); use=FStar.Algebra.CommMonoid.Equiv.fst(57,44-57,143)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_ed6514ea2e57229a44a63744c80130cd @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
  :named refinement_kinding_Tm_refine_ed6514ea2e57229a44a63744c80130cd))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6); use=FStar.Algebra.CommMonoid.Equiv.fst(50,4-50,6)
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
     (@x11 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Algebra.CommMonoid.Equiv.CM @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Algebra.CommMonoid.Equiv.cm @u1 @x10 @x11)))
    :qid subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
  :named subterm_ordering_FStar.Algebra.CommMonoid.Equiv.CM))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
        @x3)
       (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0) @x1) @x2)
         @x3))
      :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult.1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult@tok @u0))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.cm; Namespace FStar.Algebra.CommMonoid.Equiv; Name FStar.Algebra.CommMonoid.Equiv.CM; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7); use=FStar.Algebra.CommMonoid.Equiv.fst(49,5-49,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2)
     (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.cm@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
    :qid token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
  :named token_correspondence_FStar.Algebra.CommMonoid.Equiv.cm@tok))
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
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_type @u2))
      (HasType @x5 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x4 @x3 @u2 @u1))
      (HasType @x6 (FStar.Seq.Base.seq @u2 @x4))
      (HasType @x7 @x3))
     (HasType
      (FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7)
      @x3))
    :pattern ((FStar.Seq.Properties.foldr_snoc.fuel_instrumented @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
  :named token_correspondence_FStar.Seq.Properties.foldr_snoc.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1) (Prims.op_Addition @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Addition@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Addition))
  :named token_correspondence_Prims.op_Addition))
; Name-token correspondence
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1) (Prims.op_Star @x0 @x1))
    :pattern ((ApplyTT (ApplyTT Prims.op_Star@tok @x0) @x1))
    :qid token_correspondence_Prims.op_Star))
  :named token_correspondence_Prims.op_Star))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8); use=FStar.Algebra.CommMonoid.Equiv.fst(52,4-52,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType
      (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3)
      (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__mult))
; free var typing
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! ;; def=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8); use=FStar.Algebra.CommMonoid.Equiv.fst(51,4-51,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2)))
     (HasType (FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit @u0 @x1 @x2 @x3))
    :qid typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
  :named typing_FStar.Algebra.CommMonoid.Equiv.__proj__CM__item__unit))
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
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(79,4-79,15); use=FStar.IntegerIntervals.fst(79,4-79,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType
      (FStar.IntegerIntervals.indices_seq @x0)
      (Tm_refine_17d6a0887ae9558c86dba7da9cd58343 @x0)))
    :pattern ((FStar.IntegerIntervals.indices_seq @x0))
    :qid typing_FStar.IntegerIntervals.indices_seq))
  :named typing_FStar.IntegerIntervals.indices_seq))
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
;;; Fact-ids: Name FStar.Matrix.foldm; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(62,4-62,9); use=FStar.Matrix.fst(62,4-62,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 Prims.pos)
      (HasType @x4 Prims.pos)
      (HasType @x5 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x6 (FStar.Matrix.matrix @u0 @x1 @x3 @x4)))
     (HasType (FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6) @x1))
    :pattern ((FStar.Matrix.foldm @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Matrix.foldm))
  :named typing_FStar.Matrix.foldm))
; free var typing
;;; Fact-ids: Name FStar.Matrix.get_i; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(54,4-54,9); use=FStar.Matrix.fsti(54,4-54,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
     (HasType (FStar.Matrix.get_i @x0 @x1 @x2) (FStar.IntegerIntervals.under @x0)))
    :pattern ((FStar.Matrix.get_i @x0 @x1 @x2))
    :qid typing_FStar.Matrix.get_i))
  :named typing_FStar.Matrix.get_i))
; free var typing
;;; Fact-ids: Name FStar.Matrix.get_ij; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(49,4-49,10); use=FStar.Matrix.fsti(49,4-49,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.IntegerIntervals.under @x0))
      (HasType @x3 (FStar.IntegerIntervals.under @x1)))
     (HasType
      (FStar.Matrix.get_ij @x0 @x1 @x2 @x3)
      (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
    :pattern ((FStar.Matrix.get_ij @x0 @x1 @x2 @x3))
    :qid typing_FStar.Matrix.get_ij))
  :named typing_FStar.Matrix.get_ij))
; free var typing
;;; Fact-ids: Name FStar.Matrix.get_j; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(55,4-55,9); use=FStar.Matrix.fsti(55,4-55,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.IntegerIntervals.under (Prims.op_Star @x0 @x1))))
     (HasType (FStar.Matrix.get_j @x0 @x1 @x2) (FStar.IntegerIntervals.under @x1)))
    :pattern ((FStar.Matrix.get_j @x0 @x1 @x2))
    :qid typing_FStar.Matrix.get_j))
  :named typing_FStar.Matrix.get_j))
; free var typing
;;; Fact-ids: Name FStar.Matrix.ijth; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(55,4-55,8); use=FStar.Matrix.fst(55,4-55,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.pos)
      (HasType @x4 (FStar.Matrix.matrix @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.IntegerIntervals.under @x2))
      (HasType @x6 (FStar.IntegerIntervals.under @x3)))
     (HasType
      (FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6)
      (Tm_refine_7c067c17a9f6e5c93ba9f986b521b9db @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.Matrix.ijth @u0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Matrix.ijth))
  :named typing_FStar.Matrix.ijth))
; free var typing
;;; Fact-ids: Name FStar.Matrix.init; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(73,4-73,8); use=FStar.Matrix.fst(73,4-73,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.pos)
      (HasType @x4 (FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3)))
     (HasType (FStar.Matrix.init @u0 @x1 @x2 @x3 @x4) (FStar.Matrix.matrix_of @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Matrix.init @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Matrix.init))
  :named typing_FStar.Matrix.init))
; free var typing
;;; Fact-ids: Name FStar.Matrix.matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(51,5-51,11); use=FStar.Matrix.fst(51,5-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.pos) (HasType @x3 Prims.pos))
     (HasType (FStar.Matrix.matrix @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :pattern ((FStar.Matrix.matrix @u0 @x1 @x2 @x3))
    :qid typing_FStar.Matrix.matrix))
  :named typing_FStar.Matrix.matrix))
; free var typing
;;; Fact-ids: Name FStar.Matrix.matrix_generator; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(37,5-37,21); use=FStar.Matrix.fsti(37,5-37,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 Prims.pos) (HasType @x3 Prims.pos))
     (HasType (FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :pattern ((FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3))
    :qid typing_FStar.Matrix.matrix_generator))
  :named typing_FStar.Matrix.matrix_generator))
; free var typing
;;; Fact-ids: Name FStar.Matrix.matrix_of; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fsti(110,5-110,14); use=FStar.Matrix.fsti(110,5-110,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.pos)
      (HasType @x4 (FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3)))
     (HasType (FStar.Matrix.matrix_of @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :pattern ((FStar.Matrix.matrix_of @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Matrix.matrix_of))
  :named typing_FStar.Matrix.matrix_of))
; free var typing
;;; Fact-ids: Name FStar.Matrix.seq_of_matrix; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(53,4-53,17); use=FStar.Matrix.fst(53,4-53,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.pos)
      (HasType @x4 (FStar.Matrix.matrix @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_bcdb054c1bdf0a6970243b8aab50e2d0 @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Matrix.seq_of_matrix @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Matrix.seq_of_matrix))
  :named typing_FStar.Matrix.seq_of_matrix))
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
;;; Fact-ids: Name FStar.Seq.Permutation.foldm_snoc; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(72,4-72,14); use=FStar.Seq.Permutation.fsti(72,4-72,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Algebra.CommMonoid.Equiv.equiv @u0 @x1))
      (HasType @x3 (FStar.Algebra.CommMonoid.Equiv.cm @u0 @x1 @x2))
      (HasType @x4 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.Seq.Permutation.foldm_snoc @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Permutation.foldm_snoc))
  :named typing_FStar.Seq.Permutation.foldm_snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.foldr_snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(744,8-744,18); use=FStar.Seq.Properties.fsti(744,8-744,18)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_074099188c180d8cce8e7f9a880a4b74 @x3 @x2 @u1 @u0))
      (HasType @x5 (FStar.Seq.Base.seq @u1 @x3))
      (HasType @x6 @x2))
     (HasType (FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6) @x2))
    :pattern ((FStar.Seq.Properties.foldr_snoc @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Seq.Properties.foldr_snoc))
  :named typing_FStar.Seq.Properties.foldr_snoc))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.map_seq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(752,4-752,11); use=FStar.Seq.Properties.fsti(752,4-752,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (Tm_arrow_57cf062ad88ff86192177a2ff1a1d94c @x2 @x3 @u0 @u1))
      (HasType @x5 (FStar.Seq.Base.seq @u0 @x2)))
     (HasType (FStar.Seq.Properties.map_seq @u0 @u1 @x2 @x3 @x4 @x5) (FStar.Seq.Base.seq @u1 @x3)))
    :pattern ((FStar.Seq.Properties.map_seq @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.Seq.Properties.map_seq))
  :named typing_FStar.Seq.Properties.map_seq))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
; free var typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
;;; Fact-ids: Name Prims.op_Division; Namespace Prims
(assert
 (! ;; def=Prims.fst(665,4-665,15); use=Prims.fst(665,4-665,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Division @x0 @x1) Prims.int))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid typing_Prims.op_Division))
  :named typing_Prims.op_Division))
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
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
; free var typing
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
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
; typing_Tm_abs_07607a90cdec640007c6e8f2e5d63494
;;; Fact-ids: Name FStar.IntegerIntervals.indices_seq; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(84,32-84,33); use=FStar.IntegerIntervals.fst(84,46-84,47)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0)
     (Tm_arrow_257a53890f49995b0f689694ec797771 @x0))
    :pattern ((Tm_abs_07607a90cdec640007c6e8f2e5d63494 @x0))
    :qid typing_Tm_abs_07607a90cdec640007c6e8f2e5d63494))
  :named typing_Tm_abs_07607a90cdec640007c6e8f2e5d63494))
; typing_Tm_abs_c9ff1344e6045730d5ebd5616437488c
;;; Fact-ids: Name FStar.Matrix.init; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(76,24-76,63); use=FStar.Matrix.fst(76,24-76,63)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (HasType
     (Tm_abs_c9ff1344e6045730d5ebd5616437488c @x0 @x1 @x2 @u3 @x4)
     (Tm_arrow_a9b50d858f6eb2c2abc0beb16942d35d @x0 @x1 @x2 @u3))
    :pattern ((Tm_abs_c9ff1344e6045730d5ebd5616437488c @x0 @x1 @x2 @u3 @x4))
    :qid typing_Tm_abs_c9ff1344e6045730d5ebd5616437488c))
  :named typing_Tm_abs_c9ff1344e6045730d5ebd5616437488c))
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
(declare-fun uu___254 () Universe)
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
(declare-fun Tm_refine_99e5e20f053b7e22496b84212ea6682b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_99e5e20f053b7e22496b84212ea6682b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_99e5e20f053b7e22496b84212ea6682b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(184,29-184,42); use=FStar.Matrix.fst(184,29-184,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_99e5e20f053b7e22496b84212ea6682b)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Matrix.fst(184,37-184,40); use=FStar.Matrix.fst(184,37-184,40)
      (= @x1 (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_99e5e20f053b7e22496b84212ea6682b))
    :qid refinement_interpretation_Tm_refine_99e5e20f053b7e22496b84212ea6682b))
  :named refinement_interpretation_Tm_refine_99e5e20f053b7e22496b84212ea6682b))
; haseq for Tm_refine_99e5e20f053b7e22496b84212ea6682b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_99e5e20f053b7e22496b84212ea6682b))
   (Valid (Prims.hasEq U_zero Prims.pos)))
  :named haseqTm_refine_99e5e20f053b7e22496b84212ea6682b))
(declare-fun Tm_refine_07295705544891065e7a01d318c0ba51 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(184,98-184,112); use=FStar.Matrix.fst(184,98-184,112)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_07295705544891065e7a01d318c0ba51 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_07295705544891065e7a01d318c0ba51 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_07295705544891065e7a01d318c0ba51))
  :named refinement_kinding_Tm_refine_07295705544891065e7a01d318c0ba51))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(184,98-184,112); use=FStar.Matrix.fst(184,98-184,112)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_07295705544891065e7a01d318c0ba51 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Matrix.fst(184,106-184,110); use=FStar.Matrix.fst(184,106-184,110)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_07295705544891065e7a01d318c0ba51 @x2)))
    :qid refinement_interpretation_Tm_refine_07295705544891065e7a01d318c0ba51))
  :named refinement_interpretation_Tm_refine_07295705544891065e7a01d318c0ba51))
; haseq for Tm_refine_07295705544891065e7a01d318c0ba51
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(184,98-184,112); use=FStar.Matrix.fst(184,98-184,112)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_07295705544891065e7a01d318c0ba51 @x0)))
     (Valid (Prims.hasEq U_zero Prims.pos)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_07295705544891065e7a01d318c0ba51 @x0))))
    :qid haseqTm_refine_07295705544891065e7a01d318c0ba51))
  :named haseqTm_refine_07295705544891065e7a01d318c0ba51))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(184,115-186,104); use=FStar.Matrix.fst(187,4-187,40)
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
(declare-fun Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Matrix.fst(187,4-187,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
  :named refinement_kinding_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Matrix.fst(187,4-187,40)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x1))
      (BoxBool_proj_0
       (Prims.op_LessThanOrEqual
        @x1
        (FStar.Seq.Base.length
         @u2
         @x3
         (FStar.Matrix.seq_of_matrix @u2 @x3 @x4 @x5 (FStar.Matrix.init @u2 @x3 @x4 @x5 @x6)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
  :named refinement_interpretation_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
; haseq for Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Matrix.fst(187,4-187,40)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
  :named haseqTm_refine_4ab593ccb59add6e46a25d5f69ed7d75))


; _: under n -> c
(declare-fun Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c (Term Term Universe) Term)
; kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(184,91-187,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(184,91-187,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x2 @x3 @u4)))
    :qid FStar.Matrix_pre_typing_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named FStar.Matrix_pre_typing_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
; interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(184,91-187,40)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x2 @u3))
     (and
      ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(184,91-187,40)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (FStar.IntegerIntervals.under @x1)) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x2 @u3)))
    :qid FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))



(declare-fun Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8 (Term Term Universe Term Term Term Term) Term)
; typing_Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(157,49-157,91); use=FStar.Matrix.fst(187,4-187,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8 @x0 @x1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x0 @x1 @u2))
    :pattern ((Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8 @x0 @x1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8))
  :named typing_Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8))
; interpretation_Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(157,49-157,91); use=FStar.Matrix.fst(187,4-187,27)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8 @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0)
     (FStar.Seq.Permutation.foldm_snoc
      @u3
      @x2
      @x4
      @x5
      (FStar.Seq.Base.init @u3 @x2 @x6 (ApplyTT @x7 @x0))))
    :pattern ((ApplyTT (Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8 @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8))
  :named interpretation_Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_ad7df2010df7c7eaa3124f9d3f3fc650))
  :named @kick_partial_app_ad7df2010df7c7eaa3124f9d3f3fc650))






(declare-fun Tm_abs_0aa604028a233f047f02f948b76ad38a (Term Term Universe Term Term Term Term) Term)
; typing_Tm_abs_0aa604028a233f047f02f948b76ad38a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(186,59-186,101); use=FStar.Matrix.fst(187,4-187,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_0aa604028a233f047f02f948b76ad38a @x0 @x1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2))
    :pattern ((Tm_abs_0aa604028a233f047f02f948b76ad38a @x0 @x1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_0aa604028a233f047f02f948b76ad38a))
  :named typing_Tm_abs_0aa604028a233f047f02f948b76ad38a))
; interpretation_Tm_abs_0aa604028a233f047f02f948b76ad38a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(186,59-186,101); use=FStar.Matrix.fst(187,4-187,40)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_0aa604028a233f047f02f948b76ad38a @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0)
     (FStar.Seq.Permutation.foldm_snoc
      @u3
      @x2
      @x4
      @x5
      (FStar.Seq.Base.init @u3 @x2 @x6 (ApplyTT @x7 @x0))))
    :pattern ((ApplyTT (Tm_abs_0aa604028a233f047f02f948b76ad38a @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_0aa604028a233f047f02f948b76ad38a))
  :named interpretation_Tm_abs_0aa604028a233f047f02f948b76ad38a))

; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (p: Prims.pos{p = 1})
;   (n: Prims.pos)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (generator: FStar.Matrix.matrix_generator c p n)
;   (m: Prims.pos{m <= p}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       m * n >= 0 /\
;       0 <= m * n &&
;       m * n <= FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator)) /\
;       (forall (return_val:
;           j:
;           Prims.nat
;             { 0 <= j &&
;               j <= FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;             }).
;           return_val == m * n ==>
;           (forall (any_result: FStar.Seq.Base.seq c).
;               FStar.Seq.Base.slice (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;                 0
;                 (m * n) ==
;               any_result ==>
;               (forall (any_result: c).
;                   FStar.Seq.Permutation.foldm_snoc cm
;                     (FStar.Seq.Base.slice (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;                         0
;                         (m * n)) ==
;                   any_result ==>
;                   (m > 0 /\ m <= p ==> m >= 0) /\
;                   (forall (any_result: m: Prims.pos{m <= p}).
;                       m == any_result ==>
;                       (m > 0 /\ m <= p ==> m >= 0) /\
;                       (forall (_: i: Prims.nat{i < m}).
;                           _ >= 0 /\ _ < m ==> FStar.IntegerIntervals.interval_condition 0 m _) /\
;                       (forall (i: FStar.IntegerIntervals.under m).
;                           (* - Could not prove post-condition *)
;                           (n > 0 ==> n >= 0) /\
;                           (forall (any_result: Prims.pos).
;                               n == any_result ==>
;                               (FStar.IntegerIntervals.interval_condition 0 m i ==>
;                                 FStar.IntegerIntervals.interval_condition 0 p i) /\
;                               (forall (any_result: FStar.IntegerIntervals.under m).
;                                   i == any_result ==>
;                                   (forall (any_result: (_: FStar.IntegerIntervals.under n -> c)).
;                                       generator i == any_result ==>
;                                       (forall (i: Prims.int).
;                                           i >= 0 /\ i < n ==>
;                                           FStar.IntegerIntervals.interval_condition 0 n i)))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           eq.eq (FStar.Seq.Permutation.foldm_snoc cm
;                 (FStar.Seq.Base.slice (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;                     0
;                     (m * n)))
;             (FStar.Seq.Permutation.foldm_snoc cm
;                 (FStar.Seq.Base.init m
;                     (fun i ->
;                         FStar.Seq.Permutation.foldm_snoc cm (FStar.Seq.Base.init n (generator i))))) ==>
;           p pure_result) ==>
;       p = 1 /\
;       (forall (pure_result: Prims.unit).
;           eq.eq (FStar.Matrix.foldm cm (FStar.Matrix.init generator))
;             (FStar.Seq.Permutation.foldm_snoc cm
;                 (FStar.Seq.Base.init p
;                     (fun i ->
;                         FStar.Seq.Permutation.foldm_snoc cm (FStar.Seq.Base.init n (generator i))))) /\
;           eq.eq (FStar.Seq.Permutation.foldm_snoc cm
;                 (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator)))
;             (FStar.Seq.Permutation.foldm_snoc cm
;                 (FStar.Seq.Base.init p
;                     (fun i ->
;                         FStar.Seq.Permutation.foldm_snoc cm (FStar.Seq.Base.init n (generator i))))) ==>
;           p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let terminal_case_aux’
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
       (HasType @x0 (Tm_type uu___254))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___254 @x0))
       (HasType @x2 Tm_refine_99e5e20f053b7e22496b84212ea6682b)
       (HasType @x3 Prims.pos)
       (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm uu___254 @x0 @x1))
       (HasType @x5 (FStar.Matrix.matrix_generator uu___254 @x0 @x2 @x3))
       (HasType @x6 (Tm_refine_07295705544891065e7a01d318c0ba51 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fst(187,4-187,40); use=FStar.Matrix.fst(187,4-187,40)
       (forall ((@x7 Term))
        (! (implies
          (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(187,4-187,40)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(185,73-185,78)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(187,4-187,40)
            (>= (BoxInt_proj_0 (Prims.op_Star @x6 @x3)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=FStar.Matrix.fst(185,73-185,78); use=FStar.Matrix.fst(185,73-185,78)
           (or
            label_2
            (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (Prims.op_Star @x6 @x3))))
           ;; def=FStar.Matrix.fst(185,73-185,78); use=FStar.Matrix.fst(185,73-185,78)
           (or
            label_3
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual
              (Prims.op_Star @x6 @x3)
              (FStar.Seq.Base.length
               uu___254
               @x0
               (FStar.Matrix.seq_of_matrix
                uu___254
                @x0
                @x2
                @x3
                (FStar.Matrix.init uu___254 @x0 @x2 @x3 @x5))))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(187,4-187,40)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 uu___254 @x0 @x2 @x3 @x5))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(187,4-187,40)
               (= @x8 (Prims.op_Star @x6 @x3)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(187,4-187,40)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (FStar.Seq.Base.seq uu___254 @x0))
                  ;; def=FStar.Seq.Permutation.fsti(72,58-72,59); use=FStar.Matrix.fst(187,4-187,40)
                  (=
                   (FStar.Seq.Base.slice
                    uu___254
                    @x0
                    (FStar.Matrix.seq_of_matrix
                     uu___254
                     @x0
                     @x2
                     @x3
                     (FStar.Matrix.init uu___254 @x0 @x2 @x3 @x5))
                    (BoxInt 0)
                    (Prims.op_Star @x6 @x3))
                   @x9))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(187,4-187,40)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 @x0)
                     ;; def=FStar.Matrix.fst(185,11-186,103); use=FStar.Matrix.fst(187,4-187,40)
                     (=
                      (FStar.Seq.Permutation.foldm_snoc
                       uu___254
                       @x0
                       @x1
                       @x4
                       (FStar.Seq.Base.slice
                        uu___254
                        @x0
                        (FStar.Matrix.seq_of_matrix
                         uu___254
                         @x0
                         @x2
                         @x3
                         (FStar.Matrix.init uu___254 @x0 @x2 @x3 @x5))
                        (BoxInt 0)
                        (Prims.op_Star @x6 @x3)))
                      @x10))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(187,4-187,40)
                    (and
                     (implies
                      ;; def=FStar.Matrix.fst(184,106-184,110); use=FStar.Matrix.fst(187,4-187,40)
                      (and
                       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(187,4-187,40)
                       (> (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=FStar.Matrix.fst(184,106-184,110); use=FStar.Matrix.fst(187,4-187,40)
                       (<= (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x2)))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(186,37-186,38)
                      (or
                       label_4
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(187,4-187,40)
                       (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(187,4-187,40)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 (Tm_refine_07295705544891065e7a01d318c0ba51 @x2))
                         ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(187,4-187,40)
                         (= @x6 @x11))
                        ;; def=FStar.Matrix.fst(185,11-186,103); use=FStar.Matrix.fst(187,4-187,40)
                        (and
                         (implies
                          ;; def=FStar.Matrix.fst(184,106-184,110); use=FStar.Matrix.fst(187,4-187,40)
                          (and
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(187,4-187,40)
                           (> (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
                           ;; def=FStar.Matrix.fst(184,106-184,110); use=FStar.Matrix.fst(187,4-187,40)
                           (<= (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x2)))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(186,53-186,54)
                          (or
                           label_5
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(187,4-187,40)
                           (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=FStar.Matrix.fst(185,11-186,103); use=FStar.Matrix.fst(187,4-187,40)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x6))
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(187,4-187,40)
                             (>= (BoxInt_proj_0 @x12) (BoxInt_proj_0 (BoxInt 0)))
                             ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(187,4-187,40)
                             (< (BoxInt_proj_0 @x12) (BoxInt_proj_0 @x6)))
                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(186,47-186,54)
                            (or
                             label_6
                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(187,4-187,40)
                             (BoxBool_proj_0
                              (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x6 @x12))))
                           :qid @query.6))
                         ;; def=FStar.Matrix.fst(185,11-186,103); use=FStar.Matrix.fst(187,4-187,40)
                         (forall ((@x12 Term))
                          (! (implies
                            (HasType @x12 (FStar.IntegerIntervals.under @x6))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(187,4-187,40)
                            (and
                             (implies
                              ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(187,4-187,40)
                              (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(186,85-186,86)
                              (or
                               label_7
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(187,4-187,40)
                               (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(187,4-187,40)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType @x13 Prims.pos)
                                 ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(187,4-187,40)
                                 (= @x3 @x13))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(187,4-187,40)
                                (and
                                 (implies
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(187,4-187,40)
                                  (BoxBool_proj_0
                                   (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x6 @x12))
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(186,98-186,99)
                                  (or
                                   label_8
                                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(187,4-187,40)
                                   (BoxBool_proj_0
                                    (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x2 @x12))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(187,4-187,40)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 (FStar.IntegerIntervals.under @x6))
                                     ;; def=FStar.Matrix.fst(186,59-186,101); use=FStar.Matrix.fst(187,4-187,40)
                                     (= @x12 @x14))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(187,4-187,40)
                                    (forall ((@x15 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x15
                                         (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x3 @x0 uu___254))
                                        ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Matrix.fst(187,4-187,40)
                                        (= (ApplyTT @x5 @x12) @x15))
                                       ;; def=FStar.Matrix.fst(186,87-186,100); use=FStar.Matrix.fst(187,4-187,40)
                                       (forall ((@x16 Term))
                                        (! (implies
                                          (and
                                           (HasType @x16 Prims.int)
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(187,4-187,40)
                                           (>= (BoxInt_proj_0 @x16) (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(187,4-187,40)
                                           (< (BoxInt_proj_0 @x16) (BoxInt_proj_0 @x3)))
                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(186,87-186,100)
                                          (or
                                           label_9
                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(187,4-187,40)
                                           (BoxBool_proj_0
                                            (FStar.IntegerIntervals.interval_condition
                                             (BoxInt 0)
                                             @x3
                                             @x16))))
                                         :qid @query.11)))
                                      :qid @query.10)))
                                   :qid @query.9))))
                               :qid @query.8))))
                           :qid @query.7))))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(187,4-187,40)
           (forall ((@x8 Term))
            (! (implies
              (and
               (or label_10 (HasType @x8 Prims.unit))
               ;; def=FStar.Matrix.fst(185,11-186,103); use=FStar.Matrix.fst(187,4-187,40)
               (or
                label_11
                ;; def=FStar.Matrix.fst(185,11-186,103); use=FStar.Matrix.fst(187,4-187,40)
                (Valid
                 ;; def=FStar.Matrix.fst(185,11-186,103); use=FStar.Matrix.fst(187,4-187,40)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___254) @x0)
                    @x1)
                   (FStar.Seq.Permutation.foldm_snoc
                    uu___254
                    @x0
                    @x1
                    @x4
                    (FStar.Seq.Base.slice
                     uu___254
                     @x0
                     (FStar.Matrix.seq_of_matrix
                      uu___254
                      @x0
                      @x2
                      @x3
                      (FStar.Matrix.init uu___254 @x0 @x2 @x3 @x5))
                     (BoxInt 0)
                     (Prims.op_Star @x6 @x3))))
                  (FStar.Seq.Permutation.foldm_snoc
                   uu___254
                   @x0
                   @x1
                   @x4
                   (FStar.Seq.Base.init
                    uu___254
                    @x0
                    @x6
                    (Tm_abs_0aa604028a233f047f02f948b76ad38a @x6 @x0 uu___254 @x1 @x4 @x3 @x5)))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(187,4-187,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(187,4-187,40)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(187,4-187,40)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(187,4-187,40)
                (ApplyTT @x7 @x8)))
             :qid @query.13)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(187,4-187,40)
          (and
           ;; def=FStar.Matrix.fst(155,12-155,15); use=FStar.Matrix.fst(187,4-187,27)
           (or
            label_12
            ;; def=FStar.Matrix.fst(155,12-155,15); use=FStar.Matrix.fst(187,4-187,27)
            (= @x2 (BoxInt 1)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(187,4-187,40)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 Prims.unit)
               ;; def=FStar.Matrix.fst(156,11-157,93); use=FStar.Matrix.fst(187,4-187,27)
               (Valid
                ;; def=FStar.Matrix.fst(156,11-157,93); use=FStar.Matrix.fst(187,4-187,27)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___254) @x0)
                   @x1)
                  (FStar.Matrix.foldm
                   uu___254
                   @x0
                   @x1
                   @x2
                   @x3
                   @x4
                   (FStar.Matrix.init uu___254 @x0 @x2 @x3 @x5)))
                 (FStar.Seq.Permutation.foldm_snoc
                  uu___254
                  @x0
                  @x1
                  @x4
                  (FStar.Seq.Base.init
                   uu___254
                   @x0
                   @x2
                   (Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8 @x2 @x0 uu___254 @x1 @x4 @x3 @x5)))))
               ;; def=FStar.Matrix.fst(158,11-159,93); use=FStar.Matrix.fst(187,4-187,27)
               (Valid
                ;; def=FStar.Matrix.fst(158,11-159,93); use=FStar.Matrix.fst(187,4-187,27)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___254) @x0)
                   @x1)
                  (FStar.Seq.Permutation.foldm_snoc
                   uu___254
                   @x0
                   @x1
                   @x4
                   (FStar.Matrix.seq_of_matrix
                    uu___254
                    @x0
                    @x2
                    @x3
                    (FStar.Matrix.init uu___254 @x0 @x2 @x3 @x5))))
                 (FStar.Seq.Permutation.foldm_snoc
                  uu___254
                  @x0
                  @x1
                  @x4
                  (FStar.Seq.Base.init
                   uu___254
                   @x0
                   @x2
                   (Tm_abs_4de4a9e2bb75bc4a0e62fafdcb9f41b8 @x2 @x0 uu___254 @x1 @x4 @x3 @x5))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(187,4-187,40)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(187,4-187,40)
               (ApplyTT @x7 @x8)))
             :qid @query.14))))
         :qid @query.12))))
     :qid @query)))
  :named @query))
(set-option :rlimit 5000000)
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

; QUERY ID: (FStar.Matrix.terminal_case_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Matrix.matrix_seq (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Tm_refine_d78c199e421f4da80300cad4c99540d8 (Universe Term Term Term Term) Term)
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Matrix.matrix_seq
;;; Fact-ids: Name FStar.Matrix.matrix_seq; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(94,12-94,22); use=FStar.Matrix.fst(94,12-94,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Matrix.matrix_seq @u0 @x1 @x2 @x3 @x4) (FStar.Matrix.init @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.Matrix.matrix_seq @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.Matrix.matrix_seq))
  :named equation_FStar.Matrix.matrix_seq))
; haseq for Tm_refine_d78c199e421f4da80300cad4c99540d8
;;; Fact-ids: Name FStar.Matrix.matrix_seq; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(94,64-97,2); use=FStar.Matrix.fst(94,64-97,2)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d78c199e421f4da80300cad4c99540d8 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d78c199e421f4da80300cad4c99540d8 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_d78c199e421f4da80300cad4c99540d8))
  :named haseqTm_refine_d78c199e421f4da80300cad4c99540d8))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Matrix.matrix_seq; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(94,64-97,2); use=FStar.Matrix.fst(94,64-97,2)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d78c199e421f4da80300cad4c99540d8 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Matrix.fst(94,77-94,98); use=FStar.Matrix.fst(94,77-94,98)
      (= (FStar.Seq.Base.length @u2 @x3 @x1) (Prims.op_Star @x4 @x5))
      ;; def=FStar.Matrix.fst(95,2-95,76); use=FStar.Matrix.fst(95,2-95,76)
      (forall ((@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x7 (FStar.IntegerIntervals.under @x4))
          (HasType @x8 (FStar.IntegerIntervals.under @x5)))
         ;; def=FStar.Matrix.fst(95,37-95,75); use=FStar.Matrix.fst(95,37-95,75)
         (=
          (FStar.Seq.Base.index @u2 @x3 @x1 (FStar.Matrix.get_ij @x4 @x5 @x7 @x8))
          (ApplyTT (ApplyTT @x6 @x7) @x8)))
        :qid refinement_interpretation_Tm_refine_d78c199e421f4da80300cad4c99540d8.1))
      ;; def=FStar.Matrix.fst(96,2-96,79); use=FStar.Matrix.fst(96,2-96,79)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (FStar.IntegerIntervals.under (Prims.op_Star @x4 @x5)))
         ;; def=FStar.Matrix.fst(96,28-96,78); use=FStar.Matrix.fst(96,28-96,78)
         (=
          (FStar.Seq.Base.index @u2 @x3 @x1 @x7)
          (ApplyTT (ApplyTT @x6 (FStar.Matrix.get_i @x4 @x5 @x7)) (FStar.Matrix.get_j @x4 @x5 @x7))))
        :qid refinement_interpretation_Tm_refine_d78c199e421f4da80300cad4c99540d8.2))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d78c199e421f4da80300cad4c99540d8 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_d78c199e421f4da80300cad4c99540d8))
  :named refinement_interpretation_Tm_refine_d78c199e421f4da80300cad4c99540d8))
; refinement kinding
;;; Fact-ids: Name FStar.Matrix.matrix_seq; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(94,64-97,2); use=FStar.Matrix.fst(94,64-97,2)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_d78c199e421f4da80300cad4c99540d8 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_d78c199e421f4da80300cad4c99540d8 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d78c199e421f4da80300cad4c99540d8))
  :named refinement_kinding_Tm_refine_d78c199e421f4da80300cad4c99540d8))
; free var typing
;;; Fact-ids: Name FStar.Matrix.matrix_seq; Namespace FStar.Matrix
(assert
 (! ;; def=FStar.Matrix.fst(94,12-94,22); use=FStar.Matrix.fst(94,12-94,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.pos)
      (HasType @x4 (FStar.Matrix.matrix_generator @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.Matrix.matrix_seq @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_d78c199e421f4da80300cad4c99540d8 @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Matrix.matrix_seq @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Matrix.matrix_seq))
  :named typing_FStar.Matrix.matrix_seq))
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
(declare-fun uu___744 () Universe)
(declare-fun label_60 () Bool)
(declare-fun label_59 () Bool)
(declare-fun label_58 () Bool)
(declare-fun label_57 () Bool)
(declare-fun label_56 () Bool)
(declare-fun label_55 () Bool)
(declare-fun label_54 () Bool)
(declare-fun label_53 () Bool)
(declare-fun label_52 () Bool)
(declare-fun label_51 () Bool)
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
(declare-fun Tm_refine_99e5e20f053b7e22496b84212ea6682b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_99e5e20f053b7e22496b84212ea6682b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_99e5e20f053b7e22496b84212ea6682b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(191,97-191,110); use=FStar.Matrix.fst(191,97-191,110)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_99e5e20f053b7e22496b84212ea6682b)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(191,105-191,108)
      (= @x1 (BoxInt 1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_99e5e20f053b7e22496b84212ea6682b))
    :qid refinement_interpretation_Tm_refine_99e5e20f053b7e22496b84212ea6682b))
  :named refinement_interpretation_Tm_refine_99e5e20f053b7e22496b84212ea6682b))
; haseq for Tm_refine_99e5e20f053b7e22496b84212ea6682b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_99e5e20f053b7e22496b84212ea6682b))
   (Valid (Prims.hasEq U_zero Prims.pos)))
  :named haseqTm_refine_99e5e20f053b7e22496b84212ea6682b))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(191,113-193,104); use=FStar.Matrix.fst(195,3-206,38)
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
(declare-fun Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
  :named refinement_kinding_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x1))
      (BoxBool_proj_0
       (Prims.op_LessThanOrEqual
        @x1
        (FStar.Seq.Base.length
         @u2
         @x3
         (FStar.Matrix.seq_of_matrix @u2 @x3 @x4 @x5 (FStar.Matrix.init @u2 @x3 @x4 @x5 @x6)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
  :named refinement_interpretation_Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
; haseq for Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Base.fsti(64,43-64,73); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_4ab593ccb59add6e46a25d5f69ed7d75))
  :named haseqTm_refine_4ab593ccb59add6e46a25d5f69ed7d75))


; _: under n -> c
(declare-fun Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c (Term Term Universe) Term)
; kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(191,90-206,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(191,90-206,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x2 @x3 @u4)))
    :qid FStar.Matrix_pre_typing_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named FStar.Matrix_pre_typing_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
; interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(191,90-206,38)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x2 @u3))
     (and
      ;; def=FStar.Matrix.fsti(37,48-37,55); use=FStar.Matrix.fst(191,90-206,38)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (FStar.IntegerIntervals.under @x1)) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x2 @u3)))
    :qid FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))












(declare-fun Tm_abs_0aa604028a233f047f02f948b76ad38a (Term Term Universe Term Term Term Term) Term)
; typing_Tm_abs_0aa604028a233f047f02f948b76ad38a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(196,59-196,101); use=FStar.Matrix.fst(196,3-196,9)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_0aa604028a233f047f02f948b76ad38a @x0 @x1 @u2 @x3 @x4 @x5 @x6)
     (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2))
    :pattern ((Tm_abs_0aa604028a233f047f02f948b76ad38a @x0 @x1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_0aa604028a233f047f02f948b76ad38a))
  :named typing_Tm_abs_0aa604028a233f047f02f948b76ad38a))
; interpretation_Tm_abs_0aa604028a233f047f02f948b76ad38a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(196,59-196,101); use=FStar.Matrix.fst(196,3-196,9)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_0aa604028a233f047f02f948b76ad38a @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0)
     (FStar.Seq.Permutation.foldm_snoc
      @u3
      @x2
      @x4
      @x5
      (FStar.Seq.Base.init @u3 @x2 @x6 (ApplyTT @x7 @x0))))
    :pattern ((ApplyTT (Tm_abs_0aa604028a233f047f02f948b76ad38a @x1 @x2 @u3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_0aa604028a233f047f02f948b76ad38a))
  :named interpretation_Tm_abs_0aa604028a233f047f02f948b76ad38a))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok @u0) @x1) @x2))
    :pattern ((FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq @u0 @x1 @x2))
    :qid @kick_partial_app_fbd798cf32522faa140556512612b9b1))
  :named @kick_partial_app_fbd798cf32522faa140556512612b9b1))





(declare-fun Tm_refine_6d11417cef1762d3eba1b9787c2978cc (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,27-200,72); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
  :named refinement_kinding_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,27-200,72); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Matrix.fst(195,3-206,38)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(195,3-206,38)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Matrix.fst(200,33-200,72); use=FStar.Matrix.fst(195,3-206,38)
           (= (FStar.Seq.Base.index @u2 @x3 @x4 @x5) (FStar.Seq.Base.index @u2 @x3 @x6 @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Matrix.fst(195,3-206,38)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Matrix.fst(195,3-206,38)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_6d11417cef1762d3eba1b9787c2978cc.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
  :named refinement_interpretation_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
; haseq for Tm_refine_6d11417cef1762d3eba1b9787c2978cc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,27-200,72); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6d11417cef1762d3eba1b9787c2978cc))
  :named haseqTm_refine_6d11417cef1762d3eba1b9787c2978cc))
; ij: under n -> Lemma (ensures SB.index any_result ij == SB.index any_result ij)
(declare-fun Tm_arrow_f752d866506105048b8610572c8322e7 (Term Universe Term Term Term) Term)
; kinding_Tm_arrow_f752d866506105048b8610572c8322e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,16-200,72); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_f752d866506105048b8610572c8322e7 @x0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_f752d866506105048b8610572c8322e7 @x0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f752d866506105048b8610572c8322e7))
  :named kinding_Tm_arrow_f752d866506105048b8610572c8322e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,16-200,72); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f752d866506105048b8610572c8322e7 @x2 @u3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f752d866506105048b8610572c8322e7 @x2 @u3 @x4 @x5 @x6)))
    :qid FStar.Matrix_pre_typing_Tm_arrow_f752d866506105048b8610572c8322e7))
  :named FStar.Matrix_pre_typing_Tm_arrow_f752d866506105048b8610572c8322e7))
; interpretation_Tm_arrow_f752d866506105048b8610572c8322e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,16-200,72); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f752d866506105048b8610572c8322e7 @x1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Matrix.fst(200,16-200,72); use=FStar.Matrix.fst(195,3-206,38)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.IntegerIntervals.under @x1))
         (HasType (ApplyTT @x0 @x6) (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u2 @x3 @x4 @x6 @x5)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Matrix_interpretation_Tm_arrow_f752d866506105048b8610572c8322e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f752d866506105048b8610572c8322e7 @x1 @u2 @x3 @x4 @x5)))
    :qid FStar.Matrix_interpretation_Tm_arrow_f752d866506105048b8610572c8322e7))
  :named FStar.Matrix_interpretation_Tm_arrow_f752d866506105048b8610572c8322e7))
; _: under n -> prop
(declare-fun Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 (Term) Term)
; kinding_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,16-200,23); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
  :named kinding_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,16-200,23); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x2)))
    :qid FStar.Matrix_pre_typing_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
  :named FStar.Matrix_pre_typing_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
; interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,16-200,23); use=FStar.Matrix.fst(195,3-206,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x1))
     (and
      ;; def=FStar.Matrix.fst(200,16-200,23); use=FStar.Matrix.fst(195,3-206,38)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.IntegerIntervals.under @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Matrix_interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x1)))
    :qid FStar.Matrix_interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
  :named FStar.Matrix_interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))


















(declare-fun Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 (Term Universe Term Term Term) Term)
; typing_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,33-200,72); use=FStar.Matrix.fst(203,29-203,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x0))
    :pattern ((Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
  :named typing_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
; interpretation_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(200,33-200,72); use=FStar.Matrix.fst(203,29-203,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      @x3
      (FStar.Seq.Base.index @u2 @x3 @x4 @x0)
      (FStar.Seq.Base.index @u2 @x3 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
  :named interpretation_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
















; Encoding query formula : forall (c: Type)
;   (eq: FStar.Algebra.CommMonoid.Equiv.equiv c)
;   (p: Prims.pos)
;   (n: Prims.pos)
;   (cm: FStar.Algebra.CommMonoid.Equiv.cm c eq)
;   (generator: FStar.Matrix.matrix_generator c p n)
;   (m: Prims.pos{m = 1}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       m * n >= 0 /\
;       0 <= m * n &&
;       m * n <= FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator)) /\
;       (forall (return_val:
;           j:
;           Prims.nat
;             { 0 <= j &&
;               j <= FStar.Seq.Base.length (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;             }).
;           return_val == m * n ==>
;           (forall (any_result: FStar.Seq.Base.seq c).
;               FStar.Seq.Base.slice (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;                 0
;                 (m * n) ==
;               any_result ==>
;               (forall (any_result: c).
;                   FStar.Seq.Permutation.foldm_snoc cm
;                     (FStar.Seq.Base.slice (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;                         0
;                         (m * n)) ==
;                   any_result ==>
;                   (m > 0 /\ m = 1 ==> m >= 0) /\
;                   (forall (any_result: m: Prims.pos{m = 1}).
;                       m == any_result ==>
;                       (m > 0 /\ m = 1 ==> m >= 0) /\
;                       (forall (_: i: Prims.nat{i < m}).
;                           _ >= 0 /\ _ < m ==> FStar.IntegerIntervals.interval_condition 0 m _) /\
;                       (forall (i: FStar.IntegerIntervals.under m).
;                           (* - Could not prove post-condition *)
;                           (n > 0 ==> n >= 0) /\
;                           (forall (any_result: Prims.pos).
;                               n == any_result ==>
;                               (FStar.IntegerIntervals.interval_condition 0 m i ==>
;                                 FStar.IntegerIntervals.interval_condition 0 p i) /\
;                               (forall (any_result: FStar.IntegerIntervals.under m).
;                                   i == any_result ==>
;                                   (forall (any_result: (_: FStar.IntegerIntervals.under n -> c)).
;                                       generator i == any_result ==>
;                                       (forall (i: Prims.int).
;                                           i >= 0 /\ i < n ==>
;                                           FStar.IntegerIntervals.interval_condition 0 n i)))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           eq.eq (FStar.Seq.Permutation.foldm_snoc cm
;                 (FStar.Seq.Base.slice (FStar.Matrix.seq_of_matrix (FStar.Matrix.init generator))
;                     0
;                     (m * n)))
;             (FStar.Seq.Permutation.foldm_snoc cm
;                 (FStar.Seq.Base.init m
;                     (fun i ->
;                         FStar.Seq.Permutation.foldm_snoc cm (FStar.Seq.Base.init n (generator i))))) ==>
;           p pure_result) ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           FStar.IntegerIntervals.interval_condition 0 p 0 /\
;           (forall (any_result: Prims.int).
;               0 == any_result ==>
;               (forall (any_result: (_: FStar.IntegerIntervals.under n -> c)).
;                   generator 0 == any_result ==>
;                   (forall (i: Prims.int).
;                       i >= 0 /\ i < n ==> FStar.IntegerIntervals.interval_condition 0 n i) /\
;                   (forall (return_val: (i: Prims.nat{i < n} -> c)).
;                       return_val == generator 0 ==>
;                       generator 0 == return_val ==>
;                       (forall (any_result: FStar.Seq.Base.seq c).
;                           FStar.Seq.Base.init n (generator 0) == any_result ==>
;                           (forall (any_result: c).
;                               FStar.Seq.Permutation.foldm_snoc cm
;                                 (FStar.Seq.Base.init n (generator 0)) ==
;                               any_result ==>
;                               (forall (pure_result: Prims.unit).
;                                   eq.eq (FStar.Seq.Permutation.foldm_snoc cm
;                                         (FStar.Seq.Base.create 1
;                                             (FStar.Seq.Permutation.foldm_snoc cm
;                                                 (FStar.Seq.Base.init n (generator 0)))))
;                                     (FStar.Seq.Permutation.foldm_snoc cm
;                                         (FStar.Seq.Base.init n (generator 0))) ==>
;                                   (m > 0 /\ m = 1 ==> m >= 0) /\
;                                   (forall (any_result: m: Prims.pos{m = 1}).
;                                       m == any_result ==>
;                                       (m > 0 /\ m = 1 ==> m >= 0) /\
;                                       (forall (_: i: Prims.nat{i < m}).
;                                           _ >= 0 /\ _ < m ==>
;                                           FStar.IntegerIntervals.interval_condition 0 m _) /\
;                                       (forall (i: FStar.IntegerIntervals.under m).
;                                           (* - Could not prove post-condition *)
;                                           (n > 0 ==> n >= 0) /\
;                                           (forall (any_result: Prims.pos).
;                                               n == any_result ==>
;                                               (FStar.IntegerIntervals.interval_condition 0 m i ==>
;                                                 FStar.IntegerIntervals.interval_condition 0 p i) /\
;                                               (forall (any_result: FStar.IntegerIntervals.under m).
;                                                   i == any_result ==>
;                                                   (forall (any_result:
;                                                       (_: FStar.IntegerIntervals.under n -> c)).
;                                                       generator i == any_result ==>
;                                                       (forall (i: Prims.int).
;                                                           i >= 0 /\ i < n ==>
;                                                           FStar.IntegerIntervals.interval_condition 0
;                                                             n
;                                                             i))))) /\
;                                       (forall (any_result: (i: Prims.nat{i < m} -> c)).
;                                           (fun i ->
;                                               FStar.Seq.Permutation.foldm_snoc cm
;                                                 (FStar.Seq.Base.init n (generator i))) ==
;                                           any_result ==>
;                                           (forall (any_result: FStar.Seq.Base.seq c).
;                                               FStar.Seq.Base.init m
;                                                 (fun i ->
;                                                     FStar.Seq.Permutation.foldm_snoc cm
;                                                       (FStar.Seq.Base.init n (generator i))) ==
;                                               any_result ==>
;                                               (forall (any_result: c).
;                                                   FStar.Seq.Permutation.foldm_snoc cm
;                                                     (FStar.Seq.Base.init m
;                                                         (fun i ->
;                                                             FStar.Seq.Permutation.foldm_snoc cm
;                                                               (FStar.Seq.Base.init n (generator i)))
;                                                     ) ==
;                                                   any_result ==>
;                                                   (n > 0 ==> n >= 0) /\
;                                                   (forall (any_result: Prims.pos).
;                                                       n == any_result ==>
;                                                       FStar.IntegerIntervals.interval_condition 0
;                                                         p
;                                                         0 /\
;                                                       (forall (any_result: Prims.int).
;                                                           0 == any_result ==>
;                                                           (forall (any_result:
;                                                               (_: FStar.IntegerIntervals.under n
;                                                                   -> c)).
;                                                               generator 0 == any_result ==>
;                                                               (forall (i: Prims.int).
;                                                                   i >= 0 /\ i < n ==>
;                                                                   FStar.IntegerIntervals.interval_condition
;                                                                     0
;                                                                     n
;                                                                     i) /\
;                                                               (forall (return_val:
;                                                                   (i: Prims.nat{i < n} -> c)).
;                                                                   return_val == generator 0 ==>
;                                                                   generator 0 == return_val ==>
;                                                                   (forall (any_result:
;                                                                       FStar.Seq.Base.seq c).
;                                                                       FStar.Seq.Base.init n
;                                                                         (generator 0) ==
;                                                                       any_result ==>
;                                                                       (forall (any_result: c).
;                                                                           FStar.Seq.Permutation.foldm_snoc
;                                                                             cm
;                                                                             (FStar.Seq.Base.init n
;                                                                                 (generator 0)) ==
;                                                                           any_result ==>
;                                                                           (forall (any_result:
;                                                                               Prims.prop).
;                                                                               eq.eq (FStar.Seq.Permutation.foldm_snoc
;                                                                                     cm
;                                                                                     (FStar.Seq.Base.init
;                                                                                         m
;                                                                                         (fun i ->
;                                                                                             FStar.Seq.Permutation.foldm_snoc
;                                                                                               cm
;                                                                                               (FStar.Seq.Base.init
;                                                                                                   n
;                                                                                                   (generator
;                                                                                                       i
; 
;                                                                                                   ))
;                                                                                         )))
;                                                                                 (FStar.Seq.Permutation.foldm_snoc
;                                                                                     cm
;                                                                                     (FStar.Seq.Base.init
;                                                                                         n
;                                                                                         (generator 0
;                                                                                         ))) ==
;                                                                               any_result ==>
;                                                                               eq.eq (FStar.Seq.Permutation.foldm_snoc
;                                                                                     cm
;                                                                                     (FStar.Seq.Base.init
;                                                                                         m
;                                                                                         (fun i ->
;                                                                                             FStar.Seq.Permutation.foldm_snoc
;                                                                                               cm
;                                                                                               (FStar.Seq.Base.init
;                                                                                                   n
;                                                                                                   (generator
;                                                                                                       i
; 
;                                                                                                   ))
;                                                                                         )))
;                                                                                 (FStar.Seq.Permutation.foldm_snoc
;                                                                                     cm
;                                                                                     (FStar.Seq.Base.init
;                                                                                         n
;                                                                                         (generator 0
;                                                                                         ))) /\
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   eq.eq (FStar.Seq.Permutation.foldm_snoc
;                                                                                         cm
;                                                                                         (FStar.Seq.Base.init
;                                                                                             m
;                                                                                             (fun
;                                                                                                 i
;                                                                                                 ->
;                                                                                                 FStar.Seq.Permutation.foldm_snoc
;                                                                                                   cm
;                                                                                                   (FStar.Seq.Base.init
;                                                                                                       n
;                                                                                                       (
;                                                                                                         generator
;                                                                                                           i
; 
;                                                                                                       )
; 
;                                                                                                   ))
;                                                                                         ))
;                                                                                     (FStar.Seq.Permutation.foldm_snoc
;                                                                                         cm
;                                                                                         (FStar.Seq.Base.init
;                                                                                             n
;                                                                                             (generator
;                                                                                                 0))) ==>
;                                                                                   (n > 0 ==> n >= 0) /\
;                                                                                   (forall (any_result:
;                                                                                       Prims.pos).
;                                                                                       n ==
;                                                                                       any_result ==>
;                                                                                       FStar.IntegerIntervals.interval_condition
;                                                                                         0
;                                                                                         p
;                                                                                         0 /\
;                                                                                       (forall (any_result:
;                                                                                           Prims.int)
;                                                                                         .
;                                                                                           0 ==
;                                                                                           any_result ==>
;                                                                                           (forall (any_result:
;                                                                                               (
;                                                                                                     _:
;                                                                                                       FStar.IntegerIntervals.under
;                                                                                                         n
; 
;                                                                                                   -> c
;                                                                                               )).
;                                                                                               generator
;                                                                                                 0 ==
;                                                                                               any_result ==>
;                                                                                               (forall
;                                                                                                   (i:
;                                                                                                   Prims.int)
;                                                                                                 .
;                                                                                                   i >=
;                                                                                                   0 /\
;                                                                                                   i <
;                                                                                                   n ==>
;                                                                                                   FStar.IntegerIntervals.interval_condition
;                                                                                                     0
;                                                                                                     n
;                                                                                                     i
;                                                                                                   ) /\
;                                                                                               (forall
;                                                                                                   (return_val:
;                                                                                                   (
;                                                                                                         i:
;                                                                                                           Prims.nat
;                                                                                                             {
;                                                                                                               i <
;                                                                                                               n
;                                                                                                             }
;                                                                                                       -> c
;                                                                                                   ))
;                                                                                                 .
;                                                                                                   return_val ==
;                                                                                                   generator
;                                                                                                     0
;                                                                                                    ==>
;                                                                                                   generator
;                                                                                                     0
;                                                                                                    ==
;                                                                                                   return_val ==>
;                                                                                                   (forall
;                                                                                                       (any_result:
;                                                                                                       FStar.Seq.Base.seq
;                                                                                                         c
;                                                                                                       )
;                                                                                                     .
;                                                                                                       FStar.Seq.Base.init
;                                                                                                         n
;                                                                                                         (
;                                                                                                           generator
;                                                                                                             0
; 
;                                                                                                         )
;                                                                                                        ==
;                                                                                                       any_result ==>
;                                                                                                       (
;                                                                                                         n >
;                                                                                                         0 ==>
;                                                                                                         n >=
;                                                                                                         0 /\
;                                                                                                         0 <=
;                                                                                                         n &&
;                                                                                                         n <=
;                                                                                                         FStar.Seq.Base.length
;                                                                                                           (
;                                                                                                             FStar.Matrix.matrix_seq
;                                                                                                               generator
; 
;                                                                                                           )
; 
;                                                                                                       ) /\
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (any_result:
;                                                                                                           Prims.pos)
;                                                                                                         .
;                                                                                                           n ==
;                                                                                                           any_result ==>
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (any_result:
;                                                                                                               FStar.Seq.Base.seq
;                                                                                                                 c
;                                                                                                               )
;                                                                                                             .
;                                                                                                               FStar.Seq.Base.slice
;                                                                                                                 (
;                                                                                                                   FStar.Matrix.matrix_seq
;                                                                                                                     generator
; 
;                                                                                                                 )
;                                                                                                                 0
;                                                                                                                 n
;                                                                                                                ==
;                                                                                                               any_result ==>
;                                                                                                               (
;                                                                                                                 n >
;                                                                                                                 0 ==>
;                                                                                                                 n >=
;                                                                                                                 0
;                                                                                                               ) /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (ij:
;                                                                                                                   FStar.IntegerIntervals.under
;                                                                                                                     n
;                                                                                                                   )
;                                                                                                                   (_:
;                                                                                                                   Prims.squash
;                                                                                                                     Prims.l_True
;                                                                                                                   )
;                                                                                                                 .
;                                                                                                                   (* - Could not prove post-condition *)
;                                                                                                                   (
;                                                                                                                     FStar.IntegerIntervals.interval_condition
;                                                                                                                       0
;                                                                                                                       n
;                                                                                                                       ij
;                                                                                                                      ==>
;                                                                                                                     ij >=
;                                                                                                                     0 /\
;                                                                                                                     ij <
;                                                                                                                     FStar.Seq.Base.length
;                                                                                                                       any_result
; 
;                                                                                                                   ) /\
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (any_result:
;                                                                                                                       FStar.IntegerIntervals.under
;                                                                                                                         n
;                                                                                                                       )
;                                                                                                                     .
;                                                                                                                       ij ==
;                                                                                                                       any_result ==>
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (any_result:
;                                                                                                                           c)
;                                                                                                                         .
;                                                                                                                           FStar.Seq.Base.index
;                                                                                                                             any_result
;                                                                                                                             ij
;                                                                                                                            ==
;                                                                                                                           any_result ==>
;                                                                                                                           FStar.IntegerIntervals.interval_condition
;                                                                                                                             0
;                                                                                                                             n
;                                                                                                                             ij
;                                                                                                                            ==>
;                                                                                                                           ij >=
;                                                                                                                           0 /\
;                                                                                                                           ij <
;                                                                                                                           FStar.Seq.Base.length
;                                                                                                                             any_result
; 
;                                                                                                                       )
;                                                                                                                   )
;                                                                                                               ) /\
;                                                                                                               (
;                                                                                                                 n >
;                                                                                                                 0 ==>
;                                                                                                                 n >=
;                                                                                                                 0
;                                                                                                               ) /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (ij:
;                                                                                                                   FStar.IntegerIntervals.under
;                                                                                                                     n
;                                                                                                                   )
;                                                                                                                 .
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (_:
;                                                                                                                       Prims.squash
;                                                                                                                         Prims.l_True
;                                                                                                                       )
;                                                                                                                     .
;                                                                                                                       (* - Could not prove post-condition *)
;                                                                                                                       (
;                                                                                                                         FStar.IntegerIntervals.interval_condition
;                                                                                                                           0
;                                                                                                                           n
;                                                                                                                           ij
;                                                                                                                          ==>
;                                                                                                                         ij >=
;                                                                                                                         0 /\
;                                                                                                                         ij <
;                                                                                                                         FStar.Seq.Base.length
;                                                                                                                           any_result
; 
;                                                                                                                       ) /\
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (any_result:
;                                                                                                                           FStar.IntegerIntervals.under
;                                                                                                                             n
;                                                                                                                           )
;                                                                                                                         .
;                                                                                                                           ij ==
;                                                                                                                           any_result ==>
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (any_result:
;                                                                                                                               c)
;                                                                                                                             .
;                                                                                                                               FStar.Seq.Base.index
;                                                                                                                                 any_result
;                                                                                                                                 ij
;                                                                                                                                ==
;                                                                                                                               any_result ==>
;                                                                                                                               FStar.IntegerIntervals.interval_condition
;                                                                                                                                 0
;                                                                                                                                 n
;                                                                                                                                 ij
;                                                                                                                                ==>
;                                                                                                                               ij >=
;                                                                                                                               0 /\
;                                                                                                                               ij <
;                                                                                                                               FStar.Seq.Base.length
;                                                                                                                                 any_result
; 
;                                                                                                                           )
;                                                                                                                       )
;                                                                                                                   ) /\
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (p:
;                                                                                                                       Prims.pure_post
;                                                                                                                         Prims.unit
;                                                                                                                       )
;                                                                                                                     .
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (pure_result:
;                                                                                                                           Prims.unit)
;                                                                                                                         .
;                                                                                                                           FStar.Seq.Base.index
;                                                                                                                             any_result
;                                                                                                                             ij
;                                                                                                                            ==
;                                                                                                                           FStar.Seq.Base.index
;                                                                                                                             any_result
;                                                                                                                             ij
;                                                                                                                            ==>
;                                                                                                                           p
;                                                                                                                             pure_result
; 
;                                                                                                                       ) ==>
;                                                                                                                       (
;                                                                                                                         FStar.IntegerIntervals.interval_condition
;                                                                                                                           0
;                                                                                                                           n
;                                                                                                                           ij
;                                                                                                                          ==>
;                                                                                                                         ij >=
;                                                                                                                         0
;                                                                                                                       ) /\
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (any_result:
;                                                                                                                           FStar.IntegerIntervals.under
;                                                                                                                             n
;                                                                                                                           )
;                                                                                                                         .
;                                                                                                                           ij ==
;                                                                                                                           any_result ==>
;                                                                                                                           ij <
;                                                                                                                           n /\
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (pure_result:
;                                                                                                                               Prims.unit)
;                                                                                                                             .
;                                                                                                                               ij /
;                                                                                                                               n ==
;                                                                                                                               0 ==>
;                                                                                                                               (
;                                                                                                                                 FStar.IntegerIntervals.interval_condition
;                                                                                                                                   0
;                                                                                                                                   n
;                                                                                                                                   ij
;                                                                                                                                  ==>
;                                                                                                                                 ij >=
;                                                                                                                                 0
;                                                                                                                               ) /\
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (any_result:
;                                                                                                                                   FStar.IntegerIntervals.under
;                                                                                                                                     n
;                                                                                                                                   )
;                                                                                                                                 .
;                                                                                                                                   ij ==
;                                                                                                                                   any_result ==>
;                                                                                                                                   ij <
;                                                                                                                                   n /\
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (pure_result:
;                                                                                                                                       Prims.unit)
;                                                                                                                                     .
;                                                                                                                                       ij %
;                                                                                                                                       n ==
;                                                                                                                                       ij ==>
;                                                                                                                                       p
;                                                                                                                                         pure_result
; 
;                                                                                                                                   )
;                                                                                                                               )
;                                                                                                                           )
;                                                                                                                       )
;                                                                                                                   )
;                                                                                                               ) /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (any_result:
;                                                                                                                   (
; 
;                                                                                                                         ij:
;                                                                                                                           FStar.IntegerIntervals.under
;                                                                                                                             n
; 
;                                                                                                                       -> FStar.Pervasives.Lemma
;                                                                                                                         (
;                                                                                                                           ensures
;                                                                                                                           FStar.Seq.Base.index
;                                                                                                                             any_result
;                                                                                                                             ij
;                                                                                                                            ==
;                                                                                                                           FStar.Seq.Base.index
;                                                                                                                             any_result
;                                                                                                                             ij
; 
;                                                                                                                         )
;                                                                                                                   ))
;                                                                                                                 .
;                                                                                                                   (
;                                                                                                                     n >
;                                                                                                                     0 ==>
;                                                                                                                     n >=
;                                                                                                                     0
;                                                                                                                   ) /\
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (any_result:
;                                                                                                                       Prims.pos)
;                                                                                                                     .
;                                                                                                                       n ==
;                                                                                                                       any_result ==>
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (any_result:
;                                                                                                                           FStar.IntegerIntervals.interval_type
;                                                                                                                             0
;                                                                                                                             n
;                                                                                                                           )
;                                                                                                                         .
;                                                                                                                           FStar.IntegerIntervals.under
;                                                                                                                             n
;                                                                                                                            ==
;                                                                                                                           any_result ==>
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (return_val:
;                                                                                                                               FStar.IntegerIntervals.interval_type
;                                                                                                                                 0
;                                                                                                                                 n
;                                                                                                                               )
;                                                                                                                             .
;                                                                                                                               return_val ==
;                                                                                                                               FStar.IntegerIntervals.under
;                                                                                                                                 n
;                                                                                                                                ==>
;                                                                                                                               FStar.IntegerIntervals.under
;                                                                                                                                 n
;                                                                                                                                ==
;                                                                                                                               return_val ==>
;                                                                                                                               (
;                                                                                                                                 n >
;                                                                                                                                 0 ==>
;                                                                                                                                 n >=
;                                                                                                                                 0
;                                                                                                                               ) /\
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (ij:
;                                                                                                                                   FStar.IntegerIntervals.under
;                                                                                                                                     n
;                                                                                                                                   )
;                                                                                                                                 .
;                                                                                                                                   (* - Could not prove post-condition *)
;                                                                                                                                   (
;                                                                                                                                     FStar.IntegerIntervals.interval_condition
;                                                                                                                                       0
;                                                                                                                                       n
;                                                                                                                                       ij
;                                                                                                                                      ==>
;                                                                                                                                     ij >=
;                                                                                                                                     0 /\
;                                                                                                                                     ij <
;                                                                                                                                     FStar.Seq.Base.length
;                                                                                                                                       any_result
; 
;                                                                                                                                   ) /\
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (any_result:
;                                                                                                                                       FStar.IntegerIntervals.under
;                                                                                                                                         n
;                                                                                                                                       )
;                                                                                                                                     .
;                                                                                                                                       ij ==
;                                                                                                                                       any_result ==>
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (any_result:
;                                                                                                                                           c)
;                                                                                                                                         .
;                                                                                                                                           FStar.Seq.Base.index
;                                                                                                                                             any_result
;                                                                                                                                             ij
;                                                                                                                                            ==
;                                                                                                                                           any_result ==>
;                                                                                                                                           FStar.IntegerIntervals.interval_condition
;                                                                                                                                             0
;                                                                                                                                             n
;                                                                                                                                             ij
;                                                                                                                                            ==>
;                                                                                                                                           ij >=
;                                                                                                                                           0 /\
;                                                                                                                                           ij <
;                                                                                                                                           FStar.Seq.Base.length
;                                                                                                                                             any_result
; 
;                                                                                                                                       )
;                                                                                                                                   )
;                                                                                                                               ) /\
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (any_result:
;                                                                                                                                   (
; 
;                                                                                                                                         _:
;                                                                                                                                           FStar.IntegerIntervals.under
;                                                                                                                                             n
; 
;                                                                                                                                       -> Prims.prop
;                                                                                                                                   ))
;                                                                                                                                 .
;                                                                                                                                   (
;                                                                                                                                     fun
;                                                                                                                                       ij
;                                                                                                                                       ->
;                                                                                                                                       FStar.Seq.Base.index
;                                                                                                                                         any_result
;                                                                                                                                         ij
;                                                                                                                                        ==
;                                                                                                                                       FStar.Seq.Base.index
;                                                                                                                                         any_result
;                                                                                                                                         ij
; 
;                                                                                                                                   ) ==
;                                                                                                                                   any_result ==>
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (pure_result:
;                                                                                                                                       Prims.unit)
;                                                                                                                                     .
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (x:
;                                                                                                                                           FStar.IntegerIntervals.under
;                                                                                                                                             n
;                                                                                                                                           )
;                                                                                                                                         .
;                                                                                                                                           FStar.Seq.Base.index
;                                                                                                                                             any_result
;                                                                                                                                             x
;                                                                                                                                            ==
;                                                                                                                                           FStar.Seq.Base.index
;                                                                                                                                             any_result
;                                                                                                                                             x
; 
;                                                                                                                                       ) ==>
;                                                                                                                                       FStar.Seq.Base.equal
;                                                                                                                                         any_result
;                                                                                                                                         any_result
;                                                                                                                                        /\
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (pure_result:
;                                                                                                                                           Prims.unit)
;                                                                                                                                         .
;                                                                                                                                           any_result ==
;                                                                                                                                           any_result ==>
;                                                                                                                                           (
;                                                                                                                                             m >
;                                                                                                                                             0 /\
;                                                                                                                                             m =
;                                                                                                                                             1 ==>
;                                                                                                                                             m >=
;                                                                                                                                             0
;                                                                                                                                           ) /\
;                                                                                                                                           (
;                                                                                                                                             forall
;                                                                                                                                               (any_result:
;                                                                                                                                               m:
;                                                                                                                                               Prims.pos
;                                                                                                                                                 {
;                                                                                                                                                   m =
;                                                                                                                                                   1
;                                                                                                                                                 })
;                                                                                                                                             .
;                                                                                                                                               m ==
;                                                                                                                                               any_result ==>
;                                                                                                                                               (
;                                                                                                                                                 m >
;                                                                                                                                                 0 /\
;                                                                                                                                                 m =
;                                                                                                                                                 1 ==>
;                                                                                                                                                 m >=
;                                                                                                                                                 0
;                                                                                                                                               ) /\
;                                                                                                                                               (
;                                                                                                                                                 forall
;                                                                                                                                                   (_:
;                                                                                                                                                   i:
;                                                                                                                                                   Prims.nat
;                                                                                                                                                     {
;                                                                                                                                                       i <
;                                                                                                                                                       m
;                                                                                                                                                     })
;                                                                                                                                                 .
;                                                                                                                                                   _ >=
;                                                                                                                                                   0 /\
;                                                                                                                                                   _ <
;                                                                                                                                                   m ==>
;                                                                                                                                                   FStar.IntegerIntervals.interval_condition
;                                                                                                                                                     0
;                                                                                                                                                     m
;                                                                                                                                                     _
; 
;                                                                                                                                               ) /\
;                                                                                                                                               (
;                                                                                                                                                 forall
;                                                                                                                                                   (i:
;                                                                                                                                                   FStar.IntegerIntervals.under
;                                                                                                                                                     m
;                                                                                                                                                   )
;                                                                                                                                                 .
;                                                                                                                                                   (* - Could not prove post-condition *)
;                                                                                                                                                   (
;                                                                                                                                                     n >
;                                                                                                                                                     0 ==>
;                                                                                                                                                     n >=
;                                                                                                                                                     0
;                                                                                                                                                   ) /\
;                                                                                                                                                   (
;                                                                                                                                                     forall
;                                                                                                                                                       (any_result:
;                                                                                                                                                       Prims.pos)
;                                                                                                                                                     .
;                                                                                                                                                       n ==
;                                                                                                                                                       any_result ==>
;                                                                                                                                                       (
;                                                                                                                                                         FStar.IntegerIntervals.interval_condition
;                                                                                                                                                           0
;                                                                                                                                                           m
;                                                                                                                                                           i
;                                                                                                                                                          ==>
;                                                                                                                                                         FStar.IntegerIntervals.interval_condition
;                                                                                                                                                           0
;                                                                                                                                                           p
;                                                                                                                                                           i
; 
;                                                                                                                                                       ) /\
;                                                                                                                                                       (
;                                                                                                                                                         forall
;                                                                                                                                                           (any_result:
;                                                                                                                                                           FStar.IntegerIntervals.under
;                                                                                                                                                             m
;                                                                                                                                                           )
;                                                                                                                                                         .
;                                                                                                                                                           i ==
;                                                                                                                                                           any_result ==>
;                                                                                                                                                           (
;                                                                                                                                                             forall
;                                                                                                                                                               (any_result:
;                                                                                                                                                               (
; 
;                                                                                                                                                                     _:
;                                                                                                                                                                       FStar.IntegerIntervals.under
;                                                                                                                                                                         n
; 
;                                                                                                                                                                   -> c
;                                                                                                                                                               ))
;                                                                                                                                                             .
;                                                                                                                                                               generator
;                                                                                                                                                                 i
;                                                                                                                                                                ==
;                                                                                                                                                               any_result ==>
;                                                                                                                                                               (
;                                                                                                                                                                 forall
;                                                                                                                                                                   (i:
;                                                                                                                                                                   Prims.int)
;                                                                                                                                                                 .
;                                                                                                                                                                   i >=
;                                                                                                                                                                   0 /\
;                                                                                                                                                                   i <
;                                                                                                                                                                   n ==>
;                                                                                                                                                                   FStar.IntegerIntervals.interval_condition
;                                                                                                                                                                     0
;                                                                                                                                                                     n
;                                                                                                                                                                     i
; 
;                                                                                                                                                               )
;                                                                                                                                                           )
;                                                                                                                                                       )
;                                                                                                                                                   )
;                                                                                                                                               ) /\
;                                                                                                                                               (
;                                                                                                                                                 forall
;                                                                                                                                                   (any_result:
;                                                                                                                                                   (
; 
;                                                                                                                                                         i:
;                                                                                                                                                           Prims.nat
;                                                                                                                                                             {
;                                                                                                                                                               i <
;                                                                                                                                                               m
;                                                                                                                                                             }
;                                                                                                                                                       -> c
;                                                                                                                                                   ))
;                                                                                                                                                 .
;                                                                                                                                                   (
;                                                                                                                                                     fun
;                                                                                                                                                       i
;                                                                                                                                                       ->
;                                                                                                                                                       FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                         cm
;                                                                                                                                                         (
;                                                                                                                                                           FStar.Seq.Base.init
;                                                                                                                                                             n
;                                                                                                                                                             (
;                                                                                                                                                               generator
;                                                                                                                                                                 i
; 
;                                                                                                                                                             )
; 
;                                                                                                                                                         )
; 
;                                                                                                                                                   ) ==
;                                                                                                                                                   any_result ==>
;                                                                                                                                                   (
;                                                                                                                                                     forall
;                                                                                                                                                       (any_result:
;                                                                                                                                                       FStar.Seq.Base.seq
;                                                                                                                                                         c
;                                                                                                                                                       )
;                                                                                                                                                     .
;                                                                                                                                                       FStar.Seq.Base.init
;                                                                                                                                                         m
;                                                                                                                                                         (
;                                                                                                                                                           fun
;                                                                                                                                                             i
;                                                                                                                                                             ->
;                                                                                                                                                             FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                               cm
;                                                                                                                                                               (
;                                                                                                                                                                 FStar.Seq.Base.init
;                                                                                                                                                                   n
;                                                                                                                                                                   (
;                                                                                                                                                                     generator
;                                                                                                                                                                       i
; 
;                                                                                                                                                                   )
; 
;                                                                                                                                                               )
; 
;                                                                                                                                                         )
;                                                                                                                                                        ==
;                                                                                                                                                       any_result ==>
;                                                                                                                                                       (
;                                                                                                                                                         forall
;                                                                                                                                                           (any_result:
;                                                                                                                                                           c)
;                                                                                                                                                         .
;                                                                                                                                                           FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                             cm
;                                                                                                                                                             (
;                                                                                                                                                               FStar.Seq.Base.init
;                                                                                                                                                                 m
;                                                                                                                                                                 (
;                                                                                                                                                                   fun
;                                                                                                                                                                     i
;                                                                                                                                                                     ->
;                                                                                                                                                                     FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                                       cm
;                                                                                                                                                                       (
;                                                                                                                                                                         FStar.Seq.Base.init
;                                                                                                                                                                           n
;                                                                                                                                                                           (
;                                                                                                                                                                             generator
;                                                                                                                                                                               i
; 
;                                                                                                                                                                           )
; 
;                                                                                                                                                                       )
; 
;                                                                                                                                                                 )
; 
;                                                                                                                                                             )
;                                                                                                                                                            ==
;                                                                                                                                                           any_result ==>
;                                                                                                                                                           eq
;                                                                                                                                                             .eq
;                                                                                                                                                             (
;                                                                                                                                                               FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                                 cm
;                                                                                                                                                                 (
;                                                                                                                                                                   FStar.Seq.Base.init
;                                                                                                                                                                     m
;                                                                                                                                                                     (
;                                                                                                                                                                       fun
;                                                                                                                                                                         i
;                                                                                                                                                                         ->
;                                                                                                                                                                         FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                                           cm
;                                                                                                                                                                           (
;                                                                                                                                                                             FStar.Seq.Base.init
;                                                                                                                                                                               n
;                                                                                                                                                                               (
;                                                                                                                                                                                 generator
;                                                                                                                                                                                   i
; 
;                                                                                                                                                                               )
; 
;                                                                                                                                                                           )
; 
;                                                                                                                                                                     )
; 
;                                                                                                                                                                 )
; 
;                                                                                                                                                             )
;                                                                                                                                                             (
;                                                                                                                                                               FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                                 cm
;                                                                                                                                                                 any_result
; 
;                                                                                                                                                             )
;                                                                                                                                                            /\
;                                                                                                                                                           (
;                                                                                                                                                             forall
;                                                                                                                                                               (pure_result:
;                                                                                                                                                               Prims.unit)
;                                                                                                                                                             .
;                                                                                                                                                               eq
;                                                                                                                                                                 .eq
;                                                                                                                                                                 (
;                                                                                                                                                                   FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                                     cm
;                                                                                                                                                                     any_result
; 
;                                                                                                                                                                 )
;                                                                                                                                                                 (
;                                                                                                                                                                   FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                                     cm
;                                                                                                                                                                     (
;                                                                                                                                                                       FStar.Seq.Base.init
;                                                                                                                                                                         m
;                                                                                                                                                                         (
;                                                                                                                                                                           fun
;                                                                                                                                                                             i
;                                                                                                                                                                             ->
;                                                                                                                                                                             FStar.Seq.Permutation.foldm_snoc
;                                                                                                                                                                               cm
;                                                                                                                                                                               (
;                                                                                                                                                                                 FStar.Seq.Base.init
;                                                                                                                                                                                   n
;                                                                                                                                                                                   (
;                                                                                                                                                                                     generator
;                                                                                                                                                                                       i
; 
;                                                                                                                                                                                   )
; 
;                                                                                                                                                                               )
; 
;                                                                                                                                                                         )
; 
;                                                                                                                                                                     )
; 
;                                                                                                                                                                 )
;                                                                                                                                                                ==>
;                                                                                                                                                               p
;                                                                                                                                                                 pure_result
; 
;                                                                                                                                                           )
;                                                                                                                                                       )
;                                                                                                                                                   )
;                                                                                                                                               )
;                                                                                                                                           )
;                                                                                                                                       )
;                                                                                                                                   )
;                                                                                                                               )
;                                                                                                                           )
;                                                                                                                       )
;                                                                                                                   )
;                                                                                                               )
;                                                                                                           )
;                                                                                                       )
;                                                                                                   ))
;                                                                                           ))))))))))
;                                                   )))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let terminal_case_two_aux’
(push) ;; push{0
; <fuel='1' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___744))
       (HasType @x1 (FStar.Algebra.CommMonoid.Equiv.equiv uu___744 @x0))
       (HasType @x2 Prims.pos)
       (HasType @x3 Prims.pos)
       (HasType @x4 (FStar.Algebra.CommMonoid.Equiv.cm uu___744 @x0 @x1))
       (HasType @x5 (FStar.Matrix.matrix_generator uu___744 @x0 @x2 @x3))
       (HasType @x6 Tm_refine_99e5e20f053b7e22496b84212ea6682b))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
       (forall ((@x7 Term))
        (! (implies
          (HasType @x7 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
          (and
           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(192,73-192,78)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,3-206,38)
            (>= (BoxInt_proj_0 (Prims.op_Star @x6 @x3)) (BoxInt_proj_0 (BoxInt 0))))
           ;; def=FStar.Matrix.fst(192,73-192,78); use=FStar.Matrix.fst(192,73-192,78)
           (or
            label_2
            (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) (Prims.op_Star @x6 @x3))))
           ;; def=FStar.Matrix.fst(192,73-192,78); use=FStar.Matrix.fst(192,73-192,78)
           (or
            label_3
            (BoxBool_proj_0
             (Prims.op_LessThanOrEqual
              (Prims.op_Star @x6 @x3)
              (FStar.Seq.Base.length
               uu___744
               @x0
               (FStar.Matrix.seq_of_matrix
                uu___744
                @x0
                @x2
                @x3
                (FStar.Matrix.init uu___744 @x0 @x2 @x3 @x5))))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(195,3-206,38)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 (Tm_refine_4ab593ccb59add6e46a25d5f69ed7d75 uu___744 @x0 @x2 @x3 @x5))
               ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(195,3-206,38)
               (= @x8 (Prims.op_Star @x6 @x3)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
              (forall ((@x9 Term))
               (! (implies
                 (and
                  (HasType @x9 (FStar.Seq.Base.seq uu___744 @x0))
                  ;; def=FStar.Seq.Permutation.fsti(72,58-72,59); use=FStar.Matrix.fst(195,3-206,38)
                  (=
                   (FStar.Seq.Base.slice
                    uu___744
                    @x0
                    (FStar.Matrix.seq_of_matrix
                     uu___744
                     @x0
                     @x2
                     @x3
                     (FStar.Matrix.init uu___744 @x0 @x2 @x3 @x5))
                    (BoxInt 0)
                    (Prims.op_Star @x6 @x3))
                   @x9))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                 (forall ((@x10 Term))
                  (! (implies
                    (and
                     (HasType @x10 @x0)
                     ;; def=FStar.Matrix.fst(192,11-193,103); use=FStar.Matrix.fst(195,3-206,38)
                     (=
                      (FStar.Seq.Permutation.foldm_snoc
                       uu___744
                       @x0
                       @x1
                       @x4
                       (FStar.Seq.Base.slice
                        uu___744
                        @x0
                        (FStar.Matrix.seq_of_matrix
                         uu___744
                         @x0
                         @x2
                         @x3
                         (FStar.Matrix.init uu___744 @x0 @x2 @x3 @x5))
                        (BoxInt 0)
                        (Prims.op_Star @x6 @x3)))
                      @x10))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                    (and
                     (implies
                      ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(195,3-206,38)
                      (and
                       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(195,3-206,38)
                       (> (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(195,3-206,38)
                       (= @x6 (BoxInt 1)))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(193,37-193,38)
                      (or
                       label_4
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,3-206,38)
                       (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                     (forall ((@x11 Term))
                      (! (implies
                        (and
                         (HasType @x11 Tm_refine_99e5e20f053b7e22496b84212ea6682b)
                         ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(195,3-206,38)
                         (= @x6 @x11))
                        ;; def=FStar.Matrix.fst(192,11-193,103); use=FStar.Matrix.fst(195,3-206,38)
                        (and
                         (implies
                          ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(195,3-206,38)
                          (and
                           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(195,3-206,38)
                           (> (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
                           ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(195,3-206,38)
                           (= @x6 (BoxInt 1)))
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(193,53-193,54)
                          (or
                           label_5
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,3-206,38)
                           (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=FStar.Matrix.fst(192,11-193,103); use=FStar.Matrix.fst(195,3-206,38)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x6))
                             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,3-206,38)
                             (>= (BoxInt_proj_0 @x12) (BoxInt_proj_0 (BoxInt 0)))
                             ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(195,3-206,38)
                             (< (BoxInt_proj_0 @x12) (BoxInt_proj_0 @x6)))
                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(193,47-193,54)
                            (or
                             label_6
                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,3-206,38)
                             (BoxBool_proj_0
                              (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x6 @x12))))
                           :qid @query.6))
                         ;; def=FStar.Matrix.fst(192,11-193,103); use=FStar.Matrix.fst(195,3-206,38)
                         (forall ((@x12 Term))
                          (! (implies
                            (HasType @x12 (FStar.IntegerIntervals.under @x6))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                            (and
                             (implies
                              ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(195,3-206,38)
                              (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                              ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(193,85-193,86)
                              (or
                               label_7
                               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,3-206,38)
                               (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType @x13 Prims.pos)
                                 ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(195,3-206,38)
                                 (= @x3 @x13))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                (and
                                 (implies
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,3-206,38)
                                  (BoxBool_proj_0
                                   (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x6 @x12))
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(193,98-193,99)
                                  (or
                                   label_8
                                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,3-206,38)
                                   (BoxBool_proj_0
                                    (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x2 @x12))))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 (FStar.IntegerIntervals.under @x6))
                                     ;; def=FStar.Matrix.fst(193,59-193,101); use=FStar.Matrix.fst(195,3-206,38)
                                     (= @x12 @x14))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                    (forall ((@x15 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x15
                                         (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x3 @x0 uu___744))
                                        ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Matrix.fst(195,3-206,38)
                                        (= (ApplyTT @x5 @x12) @x15))
                                       ;; def=FStar.Matrix.fst(193,87-193,100); use=FStar.Matrix.fst(195,3-206,38)
                                       (forall ((@x16 Term))
                                        (! (implies
                                          (and
                                           (HasType @x16 Prims.int)
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,3-206,38)
                                           (>= (BoxInt_proj_0 @x16) (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(195,3-206,38)
                                           (< (BoxInt_proj_0 @x16) (BoxInt_proj_0 @x3)))
                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(193,87-193,100)
                                          (or
                                           label_9
                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,3-206,38)
                                           (BoxBool_proj_0
                                            (FStar.IntegerIntervals.interval_condition
                                             (BoxInt 0)
                                             @x3
                                             @x16))))
                                         :qid @query.11)))
                                      :qid @query.10)))
                                   :qid @query.9))))
                               :qid @query.8))))
                           :qid @query.7))))
                       :qid @query.5))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(195,3-206,38)
           (forall ((@x8 Term))
            (! (implies
              (and
               (or label_10 (HasType @x8 Prims.unit))
               ;; def=FStar.Matrix.fst(192,11-193,103); use=FStar.Matrix.fst(195,3-206,38)
               (or
                label_11
                ;; def=FStar.Matrix.fst(192,11-193,103); use=FStar.Matrix.fst(195,3-206,38)
                (Valid
                 ;; def=FStar.Matrix.fst(192,11-193,103); use=FStar.Matrix.fst(195,3-206,38)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok uu___744) @x0)
                    @x1)
                   (FStar.Seq.Permutation.foldm_snoc
                    uu___744
                    @x0
                    @x1
                    @x4
                    (FStar.Seq.Base.slice
                     uu___744
                     @x0
                     (FStar.Matrix.seq_of_matrix
                      uu___744
                      @x0
                      @x2
                      @x3
                      (FStar.Matrix.init uu___744 @x0 @x2 @x3 @x5))
                     (BoxInt 0)
                     (Prims.op_Star @x6 @x3))))
                  (FStar.Seq.Permutation.foldm_snoc
                   uu___744
                   @x0
                   @x1
                   @x4
                   (FStar.Seq.Base.init
                    uu___744
                    @x0
                    @x6
                    (Tm_abs_0aa604028a233f047f02f948b76ad38a @x6 @x0 uu___744 @x1 @x4 @x3 @x5)))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(195,3-206,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(195,3-206,38)
               (ApplyTT @x7 @x8)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(195,3-206,38)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(195,3-206,38)
                (ApplyTT @x7 @x8)))
             :qid @query.13)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(195,57-195,58)
            (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,57-195,58)
            (or
             label_12
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,57-195,58)
             (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
           (forall ((@x8 Term))
            (! (implies
              (and
               (HasType @x8 Prims.pos)
               ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(195,3-206,38)
               (= @x3 @x8))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
              (and
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,70-195,71)
               (or
                label_13
                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,70-195,71)
                (BoxBool_proj_0
                 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x2 (BoxInt 0))))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 Prims.int)
                   ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                   (= (BoxInt 0) @x9))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                  (forall ((@x10 Term))
                   (! (implies
                     (and
                      (HasType @x10 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x3 @x0 uu___744))
                      ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Matrix.fst(195,52-195,72)
                      (= (ApplyTT @x5 (BoxInt 0)) @x10))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                     (and
                      ;; def=FStar.Matrix.fst(195,59-195,72); use=FStar.Matrix.fst(195,59-195,72)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 Prims.int)
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(195,59-195,72)
                          (>= (BoxInt_proj_0 @x11) (BoxInt_proj_0 (BoxInt 0)))
                          ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(195,59-195,72)
                          (< (BoxInt_proj_0 @x11) (BoxInt_proj_0 @x3)))
                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,59-195,72)
                         (or
                          label_14
                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(195,59-195,72)
                          (BoxBool_proj_0
                           (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x3 @x11))))
                        :qid @query.17))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(195,3-206,38)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1 @x3 @x0 uu___744))
                          ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(195,3-206,38)
                          (= @x11 (ApplyTT @x5 (BoxInt 0)))
                          ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(195,3-206,38)
                          (= (ApplyTT @x5 (BoxInt 0)) @x11))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 (FStar.Seq.Base.seq uu___744 @x0))
                             ;; def=FStar.Seq.Permutation.fsti(72,58-72,59); use=FStar.Matrix.fst(195,3-206,38)
                             (= (FStar.Seq.Base.init uu___744 @x0 @x3 (ApplyTT @x5 (BoxInt 0))) @x12))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 @x0)
                                ;; def=FStar.Seq.Permutation.fsti(81,56-81,57); use=FStar.Matrix.fst(195,3-206,38)
                                (=
                                 (FStar.Seq.Permutation.foldm_snoc
                                  uu___744
                                  @x0
                                  @x1
                                  @x4
                                  (FStar.Seq.Base.init uu___744 @x0 @x3 (ApplyTT @x5 (BoxInt 0))))
                                 @x13))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(195,6-195,26)
                               (forall ((@x14 Term))
                                (! (implies
                                  (and
                                   (HasType @x14 Prims.unit)
                                   ;; def=FStar.Seq.Permutation.fsti(82,10-82,51); use=FStar.Matrix.fst(195,6-195,26)
                                   (Valid
                                    ;; def=FStar.Seq.Permutation.fsti(82,10-82,51); use=FStar.Matrix.fst(195,6-195,26)
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                         uu___744)
                                        @x0)
                                       @x1)
                                      (FStar.Seq.Permutation.foldm_snoc
                                       uu___744
                                       @x0
                                       @x1
                                       @x4
                                       (FStar.Seq.Base.create
                                        uu___744
                                        @x0
                                        (BoxInt 1)
                                        (FStar.Seq.Permutation.foldm_snoc
                                         uu___744
                                         @x0
                                         @x1
                                         @x4
                                         (FStar.Seq.Base.init
                                          uu___744
                                          @x0
                                          @x3
                                          (ApplyTT @x5 (BoxInt 0)))))))
                                     (FStar.Seq.Permutation.foldm_snoc
                                      uu___744
                                      @x0
                                      @x1
                                      @x4
                                      (FStar.Seq.Base.init uu___744 @x0 @x3 (ApplyTT @x5 (BoxInt 0)))))))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                  (and
                                   (implies
                                    ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(196,37-196,38)
                                    (and
                                     ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(196,37-196,38)
                                     (> (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
                                     ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(196,37-196,38)
                                     (= @x6 (BoxInt 1)))
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,37-196,38)
                                    (or
                                     label_15
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,37-196,38)
                                     (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 Tm_refine_99e5e20f053b7e22496b84212ea6682b)
                                       ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(195,3-206,38)
                                       (= @x6 @x15))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                      (and
                                       (implies
                                        ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(196,59-196,101)
                                        (and
                                         ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(196,59-196,101)
                                         (> (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))
                                         ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(196,59-196,101)
                                         (= @x6 (BoxInt 1)))
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,53-196,54)
                                        (or
                                         label_16
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,59-196,101)
                                         (>= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (BoxInt 0)))))
                                       ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                       (forall ((@x16 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x16
                                            (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x6))
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,59-196,101)
                                           (>= (BoxInt_proj_0 @x16) (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(196,59-196,101)
                                           (< (BoxInt_proj_0 @x16) (BoxInt_proj_0 @x6)))
                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(196,47-196,54)
                                          (or
                                           label_17
                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(196,59-196,101)
                                           (BoxBool_proj_0
                                            (FStar.IntegerIntervals.interval_condition
                                             (BoxInt 0)
                                             @x6
                                             @x16))))
                                         :qid @query.23))
                                       ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                       (forall ((@x16 Term))
                                        (! (implies
                                          (HasType @x16 (FStar.IntegerIntervals.under @x6))
                                          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(196,59-196,101)
                                          (and
                                           (implies
                                            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(196,85-196,86)
                                            (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                                            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,85-196,86)
                                            (or
                                             label_18
                                             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,85-196,86)
                                             (>= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(196,59-196,101)
                                           (forall ((@x17 Term))
                                            (! (implies
                                              (and
                                               (HasType @x17 Prims.pos)
                                               ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(196,59-196,101)
                                               (= @x3 @x17))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(196,59-196,101)
                                              (and
                                               (implies
                                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(196,98-196,99)
                                                (BoxBool_proj_0
                                                 (FStar.IntegerIntervals.interval_condition
                                                  (BoxInt 0)
                                                  @x6
                                                  @x16))
                                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(196,98-196,99)
                                                (or
                                                 label_19
                                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(196,98-196,99)
                                                 (BoxBool_proj_0
                                                  (FStar.IntegerIntervals.interval_condition
                                                   (BoxInt 0)
                                                   @x2
                                                   @x16))))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(196,59-196,101)
                                               (forall ((@x18 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x18 (FStar.IntegerIntervals.under @x6))
                                                   ;; def=FStar.Matrix.fst(196,59-196,101); use=FStar.Matrix.fst(196,59-196,101)
                                                   (= @x16 @x18))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(196,59-196,101)
                                                  (forall ((@x19 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x19
                                                       (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
                                                        @x3
                                                        @x0
                                                        uu___744))
                                                      ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Matrix.fst(196,80-196,100)
                                                      (= (ApplyTT @x5 @x16) @x19))
                                                     ;; def=FStar.Matrix.fst(196,87-196,100); use=FStar.Matrix.fst(196,87-196,100)
                                                     (forall ((@x20 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x20 Prims.int)
                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(196,87-196,100)
                                                         (>=
                                                          (BoxInt_proj_0 @x20)
                                                          (BoxInt_proj_0 (BoxInt 0)))
                                                         ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(196,87-196,100)
                                                         (< (BoxInt_proj_0 @x20) (BoxInt_proj_0 @x3)))
                                                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(196,87-196,100)
                                                        (or
                                                         label_20
                                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(196,87-196,100)
                                                         (BoxBool_proj_0
                                                          (FStar.IntegerIntervals.interval_condition
                                                           (BoxInt 0)
                                                           @x3
                                                           @x20))))
                                                       :qid @query.28)))
                                                    :qid @query.27)))
                                                 :qid @query.26))))
                                             :qid @query.25))))
                                         :qid @query.24))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                       (forall ((@x16 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x16
                                            (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
                                             @x6
                                             @x0
                                             uu___744))
                                           ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(195,3-206,38)
                                           (=
                                            (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                             @x6
                                             @x0
                                             uu___744
                                             @x1
                                             @x4
                                             @x3
                                             @x5)
                                            @x16))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                          (forall ((@x17 Term))
                                           (! (implies
                                             (and
                                              (HasType @x17 (FStar.Seq.Base.seq uu___744 @x0))
                                              ;; def=FStar.Seq.Permutation.fsti(72,58-72,59); use=FStar.Matrix.fst(195,3-206,38)
                                              (=
                                               (FStar.Seq.Base.init
                                                uu___744
                                                @x0
                                                @x6
                                                (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                 @x6
                                                 @x0
                                                 uu___744
                                                 @x1
                                                 @x4
                                                 @x3
                                                 @x5))
                                               @x17))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                             (forall ((@x18 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x18 @x0)
                                                 ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                 (=
                                                  (FStar.Seq.Permutation.foldm_snoc
                                                   uu___744
                                                   @x0
                                                   @x1
                                                   @x4
                                                   (FStar.Seq.Base.init
                                                    uu___744
                                                    @x0
                                                    @x6
                                                    (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                     @x6
                                                     @x0
                                                     uu___744
                                                     @x1
                                                     @x4
                                                     @x3
                                                     @x5)))
                                                  @x18))
                                                ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                (and
                                                 (implies
                                                  ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(197,37-197,38)
                                                  (> (BoxInt_proj_0 @x3) (BoxInt_proj_0 (BoxInt 0)))
                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(197,37-197,38)
                                                  (or
                                                   label_21
                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(197,37-197,38)
                                                   (>=
                                                    (BoxInt_proj_0 @x3)
                                                    (BoxInt_proj_0 (BoxInt 0)))))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                 (forall ((@x19 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x19 Prims.pos)
                                                     ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(195,3-206,38)
                                                     (= @x3 @x19))
                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                    (and
                                                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(197,50-197,51)
                                                     (or
                                                      label_22
                                                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(197,50-197,51)
                                                      (BoxBool_proj_0
                                                       (FStar.IntegerIntervals.interval_condition
                                                        (BoxInt 0)
                                                        @x2
                                                        (BoxInt 0))))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                     (forall ((@x20 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x20 Prims.int)
                                                         ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                         (= (BoxInt 0) @x20))
                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                        (forall ((@x21 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x21
                                                             (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
                                                              @x3
                                                              @x0
                                                              uu___744))
                                                            ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Matrix.fst(197,32-197,52)
                                                            (= (ApplyTT @x5 (BoxInt 0)) @x21))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                           (and
                                                            ;; def=FStar.Matrix.fst(197,39-197,52); use=FStar.Matrix.fst(197,39-197,52)
                                                            (forall ((@x22 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x22 Prims.int)
                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(197,39-197,52)
                                                                (>=
                                                                 (BoxInt_proj_0 @x22)
                                                                 (BoxInt_proj_0 (BoxInt 0)))
                                                                ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(197,39-197,52)
                                                                (<
                                                                 (BoxInt_proj_0 @x22)
                                                                 (BoxInt_proj_0 @x3)))
                                                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(197,39-197,52)
                                                               (or
                                                                label_23
                                                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(197,39-197,52)
                                                                (BoxBool_proj_0
                                                                 (FStar.IntegerIntervals.interval_condition
                                                                  (BoxInt 0)
                                                                  @x3
                                                                  @x22))))
                                                              :qid @query.35))
                                                            ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(195,3-206,38)
                                                            (forall ((@x22 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x22
                                                                 (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
                                                                  @x3
                                                                  @x0
                                                                  uu___744))
                                                                ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(195,3-206,38)
                                                                (= @x22 (ApplyTT @x5 (BoxInt 0)))
                                                                ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(195,3-206,38)
                                                                (= (ApplyTT @x5 (BoxInt 0)) @x22))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                               (forall ((@x23 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x23
                                                                    (FStar.Seq.Base.seq uu___744 @x0))
                                                                   ;; def=FStar.Seq.Permutation.fsti(72,58-72,59); use=FStar.Matrix.fst(195,3-206,38)
                                                                   (=
                                                                    (FStar.Seq.Base.init
                                                                     uu___744
                                                                     @x0
                                                                     @x3
                                                                     (ApplyTT @x5 (BoxInt 0)))
                                                                    @x23))
                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                  (forall ((@x24 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType @x24 @x0)
                                                                      ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                                      (=
                                                                       (FStar.Seq.Permutation.foldm_snoc
                                                                        uu___744
                                                                        @x0
                                                                        @x1
                                                                        @x4
                                                                        (FStar.Seq.Base.init
                                                                         uu___744
                                                                         @x0
                                                                         @x3
                                                                         (ApplyTT @x5 (BoxInt 0))))
                                                                       @x24))
                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                     (forall ((@x25 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType @x25 Prims.prop)
                                                                         ;; def=Prims.fst(620,13-620,14); use=FStar.Matrix.fst(195,3-206,38)
                                                                         (=
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                               uu___744)
                                                                              @x0)
                                                                             @x1)
                                                                            (FStar.Seq.Permutation.foldm_snoc
                                                                             uu___744
                                                                             @x0
                                                                             @x1
                                                                             @x4
                                                                             (FStar.Seq.Base.init
                                                                              uu___744
                                                                              @x0
                                                                              @x6
                                                                              (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                               @x6
                                                                               @x0
                                                                               uu___744
                                                                               @x1
                                                                               @x4
                                                                               @x3
                                                                               @x5))))
                                                                           (FStar.Seq.Permutation.foldm_snoc
                                                                            uu___744
                                                                            @x0
                                                                            @x1
                                                                            @x4
                                                                            (FStar.Seq.Base.init
                                                                             uu___744
                                                                             @x0
                                                                             @x3
                                                                             (ApplyTT @x5 (BoxInt 0)))))
                                                                          @x25))
                                                                        ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(196,3-196,9)
                                                                        (and
                                                                         ;; def=FStar.Matrix.fst(196,10-197,54); use=FStar.Matrix.fst(196,3-196,9)
                                                                         (or
                                                                          label_24
                                                                          ;; def=FStar.Matrix.fst(196,10-197,54); use=FStar.Matrix.fst(196,3-196,9)
                                                                          (Valid
                                                                           ;; def=FStar.Matrix.fst(196,10-197,54); use=FStar.Matrix.fst(196,3-196,9)
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                uu___744)
                                                                               @x0)
                                                                              @x1)
                                                                             (FStar.Seq.Permutation.foldm_snoc
                                                                              uu___744
                                                                              @x0
                                                                              @x1
                                                                              @x4
                                                                              (FStar.Seq.Base.init
                                                                               uu___744
                                                                               @x0
                                                                               @x6
                                                                               (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                                @x6
                                                                                @x0
                                                                                uu___744
                                                                                @x1
                                                                                @x4
                                                                                @x3
                                                                                @x5))))
                                                                            (FStar.Seq.Permutation.foldm_snoc
                                                                             uu___744
                                                                             @x0
                                                                             @x1
                                                                             @x4
                                                                             (FStar.Seq.Base.init
                                                                              uu___744
                                                                              @x0
                                                                              @x3
                                                                              (ApplyTT
                                                                               @x5
                                                                               (BoxInt 0)))))))
                                                                         ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(196,3-196,9)
                                                                         (forall ((@x26 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x26
                                                                              Prims.unit)
                                                                             ;; def=FStar.Matrix.fst(196,10-197,54); use=FStar.Matrix.fst(196,3-196,9)
                                                                             (Valid
                                                                              ;; def=FStar.Matrix.fst(196,10-197,54); use=FStar.Matrix.fst(196,3-196,9)
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                   uu___744)
                                                                                  @x0)
                                                                                 @x1)
                                                                                (FStar.Seq.Permutation.foldm_snoc
                                                                                 uu___744
                                                                                 @x0
                                                                                 @x1
                                                                                 @x4
                                                                                 (FStar.Seq.Base.init
                                                                                  uu___744
                                                                                  @x0
                                                                                  @x6
                                                                                  (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                                   @x6
                                                                                   @x0
                                                                                   uu___744
                                                                                   @x1
                                                                                   @x4
                                                                                   @x3
                                                                                   @x5))))
                                                                               (FStar.Seq.Permutation.foldm_snoc
                                                                                uu___744
                                                                                @x0
                                                                                @x1
                                                                                @x4
                                                                                (FStar.Seq.Base.init
                                                                                 uu___744
                                                                                 @x0
                                                                                 @x3
                                                                                 (ApplyTT
                                                                                  @x5
                                                                                  (BoxInt 0)))))))
                                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                            (and
                                                                             (implies
                                                                              ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(198,22-198,23)
                                                                              (>
                                                                               (BoxInt_proj_0 @x3)
                                                                               (BoxInt_proj_0
                                                                                (BoxInt 0)))
                                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(198,22-198,23)
                                                                              (or
                                                                               label_25
                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(198,22-198,23)
                                                                               (>=
                                                                                (BoxInt_proj_0 @x3)
                                                                                (BoxInt_proj_0
                                                                                 (BoxInt 0)))))
                                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                             (forall ((@x27 Term))
                                                                              (! (implies
                                                                                (and
                                                                                 (HasType
                                                                                  @x27
                                                                                  Prims.pos)
                                                                                 ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(195,3-206,38)
                                                                                 (= @x3 @x27))
                                                                                ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                (and
                                                                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(198,35-198,36)
                                                                                 (or
                                                                                  label_26
                                                                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(198,35-198,36)
                                                                                  (BoxBool_proj_0
                                                                                   (FStar.IntegerIntervals.interval_condition
                                                                                    (BoxInt 0)
                                                                                    @x2
                                                                                    (BoxInt 0))))
                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                 (forall
                                                                                   ((@x28 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x28
                                                                                      Prims.int)
                                                                                     ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                                                     (=
                                                                                      (BoxInt 0)
                                                                                      @x28))
                                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                    (forall
                                                                                      ((@x29 Term))
                                                                                     (! (implies
                                                                                       (and
                                                                                        (HasType
                                                                                         @x29
                                                                                         (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
                                                                                          @x3
                                                                                          @x0
                                                                                          uu___744))
                                                                                        ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Matrix.fst(198,17-198,37)
                                                                                        (=
                                                                                         (ApplyTT
                                                                                          @x5
                                                                                          (BoxInt 0))
                                                                                         @x29))
                                                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                       (and
                                                                                        ;; def=FStar.Matrix.fst(198,24-198,37); use=FStar.Matrix.fst(198,24-198,37)
                                                                                        (forall
                                                                                          ((@x30
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x30
                                                                                             Prims.int)
                                                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(198,24-198,37)
                                                                                            (>=
                                                                                             (BoxInt_proj_0
                                                                                              @x30)
                                                                                             (BoxInt_proj_0
                                                                                              (BoxInt
                                                                                               0)))
                                                                                            ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(198,24-198,37)
                                                                                            (<
                                                                                             (BoxInt_proj_0
                                                                                              @x30)
                                                                                             (BoxInt_proj_0
                                                                                              @x3)))
                                                                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(198,24-198,37)
                                                                                           (or
                                                                                            label_27
                                                                                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(198,24-198,37)
                                                                                            (BoxBool_proj_0
                                                                                             (FStar.IntegerIntervals.interval_condition
                                                                                              (BoxInt
                                                                                               0)
                                                                                              @x3
                                                                                              @x30))))
                                                                                          :qid
                                                                                           @query.44))
                                                                                        ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(195,3-206,38)
                                                                                        (forall
                                                                                          ((@x30
                                                                                            Term))
                                                                                         (! (implies
                                                                                           (and
                                                                                            (HasType
                                                                                             @x30
                                                                                             (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
                                                                                              @x3
                                                                                              @x0
                                                                                              uu___744))
                                                                                            ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(195,3-206,38)
                                                                                            (=
                                                                                             @x30
                                                                                             (ApplyTT
                                                                                              @x5
                                                                                              (BoxInt
                                                                                               0)))
                                                                                            ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(195,3-206,38)
                                                                                            (=
                                                                                             (ApplyTT
                                                                                              @x5
                                                                                              (BoxInt
                                                                                               0))
                                                                                             @x30))
                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                           (forall
                                                                                             ((@x31
                                                                                               Term))
                                                                                            (! (implies
                                                                                              (and
                                                                                               (HasType
                                                                                                @x31
                                                                                                (FStar.Seq.Base.seq
                                                                                                 uu___744
                                                                                                 @x0))
                                                                                               ;; def=FStar.Matrix.fst(198,7-198,37); use=FStar.Matrix.fst(198,7-198,37)
                                                                                               (=
                                                                                                (FStar.Seq.Base.init
                                                                                                 uu___744
                                                                                                 @x0
                                                                                                 @x3
                                                                                                 (ApplyTT
                                                                                                  @x5
                                                                                                  (BoxInt
                                                                                                   0)))
                                                                                                @x31))
                                                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                              (and
                                                                                               (implies
                                                                                                ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(199,49-199,50)
                                                                                                (>
                                                                                                 (BoxInt_proj_0
                                                                                                  @x3)
                                                                                                 (BoxInt_proj_0
                                                                                                  (BoxInt
                                                                                                   0)))
                                                                                                ;; def=FStar.Seq.Base.fsti(64,49-64,72); use=FStar.Matrix.fst(199,49-199,50)
                                                                                                (and
                                                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(199,49-199,50)
                                                                                                 (or
                                                                                                  label_28
                                                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(199,49-199,50)
                                                                                                  (>=
                                                                                                   (BoxInt_proj_0
                                                                                                    @x3)
                                                                                                   (BoxInt_proj_0
                                                                                                    (BoxInt
                                                                                                     0))))
                                                                                                 ;; def=FStar.Matrix.fst(191,43-191,44); use=FStar.Matrix.fst(199,49-199,50)
                                                                                                 (or
                                                                                                  label_29
                                                                                                  (BoxBool_proj_0
                                                                                                   (Prims.op_LessThanOrEqual
                                                                                                    (BoxInt
                                                                                                     0)
                                                                                                    @x3)))
                                                                                                 ;; def=FStar.Matrix.fst(191,43-191,44); use=FStar.Matrix.fst(199,49-199,50)
                                                                                                 (or
                                                                                                  label_30
                                                                                                  (BoxBool_proj_0
                                                                                                   (Prims.op_LessThanOrEqual
                                                                                                    @x3
                                                                                                    (FStar.Seq.Base.length
                                                                                                     uu___744
                                                                                                     @x0
                                                                                                     (FStar.Matrix.matrix_seq
                                                                                                      uu___744
                                                                                                      @x0
                                                                                                      @x2
                                                                                                      @x3
                                                                                                      @x5)))))))
                                                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                               (forall
                                                                                                 ((@x32
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x32
                                                                                                    Prims.pos)
                                                                                                   ;; def=FStar.Seq.Base.fsti(64,43-64,44); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                   (=
                                                                                                    @x3
                                                                                                    @x32))
                                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                  (forall
                                                                                                    ((@x33
                                                                                                      Term))
                                                                                                   (! (implies
                                                                                                     (and
                                                                                                      (HasType
                                                                                                       @x33
                                                                                                       (FStar.Seq.Base.seq
                                                                                                        uu___744
                                                                                                        @x0))
                                                                                                      ;; def=FStar.Matrix.fst(199,7-199,50); use=FStar.Matrix.fst(199,7-199,50)
                                                                                                      (=
                                                                                                       (FStar.Seq.Base.slice
                                                                                                        uu___744
                                                                                                        @x0
                                                                                                        (FStar.Matrix.matrix_seq
                                                                                                         uu___744
                                                                                                         @x0
                                                                                                         @x2
                                                                                                         @x3
                                                                                                         @x5)
                                                                                                        (BoxInt
                                                                                                         0)
                                                                                                        @x3)
                                                                                                       @x33))
                                                                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                     (and
                                                                                                      (implies
                                                                                                       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                       (>
                                                                                                        (BoxInt_proj_0
                                                                                                         @x3)
                                                                                                        (BoxInt_proj_0
                                                                                                         (BoxInt
                                                                                                          0)))
                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                       (or
                                                                                                        label_31
                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                        (>=
                                                                                                         (BoxInt_proj_0
                                                                                                          @x3)
                                                                                                         (BoxInt_proj_0
                                                                                                          (BoxInt
                                                                                                           0)))))
                                                                                                      ;; def=FStar.Matrix.fst(199,53-206,38); use=FStar.Matrix.fst(199,53-206,38)
                                                                                                      (forall
                                                                                                        ((@x34
                                                                                                          Term)
                                                                                                         (@x35
                                                                                                          Term))
                                                                                                       (! (implies
                                                                                                         (and
                                                                                                          (HasType
                                                                                                           @x34
                                                                                                           (FStar.IntegerIntervals.under
                                                                                                            @x3))
                                                                                                          (HasType
                                                                                                           @x35
                                                                                                           Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
                                                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(200,33-200,72)
                                                                                                         (and
                                                                                                          (implies
                                                                                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                           (BoxBool_proj_0
                                                                                                            (FStar.IntegerIntervals.interval_condition
                                                                                                             (BoxInt
                                                                                                              0)
                                                                                                             @x3
                                                                                                             @x34))
                                                                                                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                           (and
                                                                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                            (or
                                                                                                             label_32
                                                                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                             (>=
                                                                                                              (BoxInt_proj_0
                                                                                                               @x34)
                                                                                                              (BoxInt_proj_0
                                                                                                               (BoxInt
                                                                                                                0))))
                                                                                                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                            (or
                                                                                                             label_33
                                                                                                             ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                             (<
                                                                                                              (BoxInt_proj_0
                                                                                                               @x34)
                                                                                                              (BoxInt_proj_0
                                                                                                               (FStar.Seq.Base.length
                                                                                                                uu___744
                                                                                                                @x0
                                                                                                                @x33))))))
                                                                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(200,33-200,72)
                                                                                                          (forall
                                                                                                            ((@x36
                                                                                                              Term))
                                                                                                           (! (implies
                                                                                                             (and
                                                                                                              (HasType
                                                                                                               @x36
                                                                                                               (FStar.IntegerIntervals.under
                                                                                                                @x3))
                                                                                                              ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Matrix.fst(200,33-200,72)
                                                                                                              (=
                                                                                                               @x34
                                                                                                               @x36))
                                                                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(200,33-200,72)
                                                                                                             (forall
                                                                                                               ((@x37
                                                                                                                 Term))
                                                                                                              (! (implies
                                                                                                                (and
                                                                                                                 (HasType
                                                                                                                  @x37
                                                                                                                  @x0)
                                                                                                                 ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fst(200,33-200,72)
                                                                                                                 (=
                                                                                                                  (FStar.Seq.Base.index
                                                                                                                   uu___744
                                                                                                                   @x0
                                                                                                                   @x33
                                                                                                                   @x34)
                                                                                                                  @x37)
                                                                                                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                 (BoxBool_proj_0
                                                                                                                  (FStar.IntegerIntervals.interval_condition
                                                                                                                   (BoxInt
                                                                                                                    0)
                                                                                                                   @x3
                                                                                                                   @x34)))
                                                                                                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                (and
                                                                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                 (or
                                                                                                                  label_34
                                                                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                  (>=
                                                                                                                   (BoxInt_proj_0
                                                                                                                    @x34)
                                                                                                                   (BoxInt_proj_0
                                                                                                                    (BoxInt
                                                                                                                     0))))
                                                                                                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                 (or
                                                                                                                  label_35
                                                                                                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                  (<
                                                                                                                   (BoxInt_proj_0
                                                                                                                    @x34)
                                                                                                                   (BoxInt_proj_0
                                                                                                                    (FStar.Seq.Base.length
                                                                                                                     uu___744
                                                                                                                     @x0
                                                                                                                     @x31))))))
                                                                                                               :qid
                                                                                                                @query.51)))
                                                                                                            :qid
                                                                                                             @query.50))))
                                                                                                        :qid
                                                                                                         @query.49))
                                                                                                      (implies
                                                                                                       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                       (>
                                                                                                        (BoxInt_proj_0
                                                                                                         @x3)
                                                                                                        (BoxInt_proj_0
                                                                                                         (BoxInt
                                                                                                          0)))
                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                       (or
                                                                                                        label_36
                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                        (>=
                                                                                                         (BoxInt_proj_0
                                                                                                          @x3)
                                                                                                         (BoxInt_proj_0
                                                                                                          (BoxInt
                                                                                                           0)))))
                                                                                                      ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                      (forall
                                                                                                        ((@x34
                                                                                                          Term))
                                                                                                       (! (implies
                                                                                                         (HasType
                                                                                                          @x34
                                                                                                          (FStar.IntegerIntervals.under
                                                                                                           @x3))
                                                                                                         ;; def=Prims.fst(373,4-373,44); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                         (and
                                                                                                          ;; def=FStar.Matrix.fst(201,5-202,31); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                          (forall
                                                                                                            ((@x35
                                                                                                              Term))
                                                                                                           (! (implies
                                                                                                             (HasType
                                                                                                              @x35
                                                                                                              Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
                                                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                             (and
                                                                                                              (implies
                                                                                                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                               (BoxBool_proj_0
                                                                                                                (FStar.IntegerIntervals.interval_condition
                                                                                                                 (BoxInt
                                                                                                                  0)
                                                                                                                 @x3
                                                                                                                 @x34))
                                                                                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                               (and
                                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                                (or
                                                                                                                 label_37
                                                                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                 (>=
                                                                                                                  (BoxInt_proj_0
                                                                                                                   @x34)
                                                                                                                  (BoxInt_proj_0
                                                                                                                   (BoxInt
                                                                                                                    0))))
                                                                                                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                                (or
                                                                                                                 label_38
                                                                                                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                 (<
                                                                                                                  (BoxInt_proj_0
                                                                                                                   @x34)
                                                                                                                  (BoxInt_proj_0
                                                                                                                   (FStar.Seq.Base.length
                                                                                                                    uu___744
                                                                                                                    @x0
                                                                                                                    @x33))))))
                                                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                              (forall
                                                                                                                ((@x36
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (and
                                                                                                                  (HasType
                                                                                                                   @x36
                                                                                                                   (FStar.IntegerIntervals.under
                                                                                                                    @x3))
                                                                                                                  ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                  (=
                                                                                                                   @x34
                                                                                                                   @x36))
                                                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                 (forall
                                                                                                                   ((@x37
                                                                                                                     Term))
                                                                                                                  (! (implies
                                                                                                                    (and
                                                                                                                     (HasType
                                                                                                                      @x37
                                                                                                                      @x0)
                                                                                                                     ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                     (=
                                                                                                                      (FStar.Seq.Base.index
                                                                                                                       uu___744
                                                                                                                       @x0
                                                                                                                       @x33
                                                                                                                       @x34)
                                                                                                                      @x37)
                                                                                                                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                     (BoxBool_proj_0
                                                                                                                      (FStar.IntegerIntervals.interval_condition
                                                                                                                       (BoxInt
                                                                                                                        0)
                                                                                                                       @x3
                                                                                                                       @x34)))
                                                                                                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                    (and
                                                                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                     (or
                                                                                                                      label_39
                                                                                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                      (>=
                                                                                                                       (BoxInt_proj_0
                                                                                                                        @x34)
                                                                                                                       (BoxInt_proj_0
                                                                                                                        (BoxInt
                                                                                                                         0))))
                                                                                                                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                     (or
                                                                                                                      label_40
                                                                                                                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                      (<
                                                                                                                       (BoxInt_proj_0
                                                                                                                        @x34)
                                                                                                                       (BoxInt_proj_0
                                                                                                                        (FStar.Seq.Base.length
                                                                                                                         uu___744
                                                                                                                         @x0
                                                                                                                         @x31))))))
                                                                                                                   :qid
                                                                                                                    @query.55)))
                                                                                                                :qid
                                                                                                                 @query.54))))
                                                                                                            :qid
                                                                                                             @query.53))
                                                                                                          ;; def=Prims.fst(373,4-373,44); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                          (forall
                                                                                                            ((@x35
                                                                                                              Term))
                                                                                                           (! (implies
                                                                                                             (and
                                                                                                              (HasType
                                                                                                               @x35
                                                                                                               (Prims.pure_post
                                                                                                                U_zero
                                                                                                                Prims.unit))
                                                                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                              (forall
                                                                                                                ((@x36
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (and
                                                                                                                  (or
                                                                                                                   label_41
                                                                                                                   (HasType
                                                                                                                    @x36
                                                                                                                    Prims.unit))
                                                                                                                  ;; def=FStar.Matrix.fst(200,33-200,72); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                  (or
                                                                                                                   label_42
                                                                                                                   ;; def=FStar.Matrix.fst(200,33-200,72); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                   (=
                                                                                                                    (FStar.Seq.Base.index
                                                                                                                     uu___744
                                                                                                                     @x0
                                                                                                                     @x33
                                                                                                                     @x34)
                                                                                                                    (FStar.Seq.Base.index
                                                                                                                     uu___744
                                                                                                                     @x0
                                                                                                                     @x31
                                                                                                                     @x34))))
                                                                                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                 (Valid
                                                                                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                  (ApplyTT
                                                                                                                   @x35
                                                                                                                   @x36)))
                                                                                                                :pattern
                                                                                                                 (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                  (Valid
                                                                                                                   ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                   (ApplyTT
                                                                                                                    @x35
                                                                                                                    @x36)))
                                                                                                                :qid
                                                                                                                 @query.57)))
                                                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                             (and
                                                                                                              (implies
                                                                                                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(201,27-201,29)
                                                                                                               (BoxBool_proj_0
                                                                                                                (FStar.IntegerIntervals.interval_condition
                                                                                                                 (BoxInt
                                                                                                                  0)
                                                                                                                 @x3
                                                                                                                 @x34))
                                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(201,27-201,29)
                                                                                                               (or
                                                                                                                label_43
                                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(201,27-201,29)
                                                                                                                (>=
                                                                                                                 (BoxInt_proj_0
                                                                                                                  @x34)
                                                                                                                 (BoxInt_proj_0
                                                                                                                  (BoxInt
                                                                                                                   0)))))
                                                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                              (forall
                                                                                                                ((@x36
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (and
                                                                                                                  (HasType
                                                                                                                   @x36
                                                                                                                   (FStar.IntegerIntervals.under
                                                                                                                    @x3))
                                                                                                                  ;; def=FStar.Math.Lemmas.fsti(185,15-185,16); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                  (=
                                                                                                                   @x34
                                                                                                                   @x36))
                                                                                                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(201,17-201,26)
                                                                                                                 (and
                                                                                                                  ;; def=FStar.Math.Lemmas.fsti(185,48-185,53); use=FStar.Matrix.fst(201,17-201,26)
                                                                                                                  (or
                                                                                                                   label_44
                                                                                                                   ;; def=FStar.Math.Lemmas.fsti(185,48-185,53); use=FStar.Matrix.fst(201,17-201,26)
                                                                                                                   (<
                                                                                                                    (BoxInt_proj_0
                                                                                                                     @x34)
                                                                                                                    (BoxInt_proj_0
                                                                                                                     @x3)))
                                                                                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(201,17-201,26)
                                                                                                                  (forall
                                                                                                                    ((@x37
                                                                                                                      Term))
                                                                                                                   (! (implies
                                                                                                                     (and
                                                                                                                      (HasType
                                                                                                                       @x37
                                                                                                                       Prims.unit)
                                                                                                                      ;; def=FStar.Math.Lemmas.fsti(185,64-185,74); use=FStar.Matrix.fst(201,17-201,26)
                                                                                                                      (=
                                                                                                                       (Prims.op_Division
                                                                                                                        @x34
                                                                                                                        @x3)
                                                                                                                       (BoxInt
                                                                                                                        0)))
                                                                                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                     (and
                                                                                                                      (implies
                                                                                                                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(202,27-202,29)
                                                                                                                       (BoxBool_proj_0
                                                                                                                        (FStar.IntegerIntervals.interval_condition
                                                                                                                         (BoxInt
                                                                                                                          0)
                                                                                                                         @x3
                                                                                                                         @x34))
                                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(202,27-202,29)
                                                                                                                       (or
                                                                                                                        label_45
                                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(202,27-202,29)
                                                                                                                        (>=
                                                                                                                         (BoxInt_proj_0
                                                                                                                          @x34)
                                                                                                                         (BoxInt_proj_0
                                                                                                                          (BoxInt
                                                                                                                           0)))))
                                                                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                      (forall
                                                                                                                        ((@x38
                                                                                                                          Term))
                                                                                                                       (! (implies
                                                                                                                         (and
                                                                                                                          (HasType
                                                                                                                           @x38
                                                                                                                           (FStar.IntegerIntervals.under
                                                                                                                            @x3))
                                                                                                                          ;; def=FStar.Math.Lemmas.fsti(187,15-187,16); use=FStar.Matrix.fst(201,5-202,31)
                                                                                                                          (=
                                                                                                                           @x34
                                                                                                                           @x38))
                                                                                                                         ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(202,17-202,26)
                                                                                                                         (and
                                                                                                                          ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=FStar.Matrix.fst(202,17-202,26)
                                                                                                                          (or
                                                                                                                           label_46
                                                                                                                           ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=FStar.Matrix.fst(202,17-202,26)
                                                                                                                           (<
                                                                                                                            (BoxInt_proj_0
                                                                                                                             @x34)
                                                                                                                            (BoxInt_proj_0
                                                                                                                             @x3)))
                                                                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(202,17-202,26)
                                                                                                                          (forall
                                                                                                                            ((@x39
                                                                                                                              Term))
                                                                                                                           (! (implies
                                                                                                                             (and
                                                                                                                              (HasType
                                                                                                                               @x39
                                                                                                                               Prims.unit)
                                                                                                                              ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=FStar.Matrix.fst(202,17-202,26)
                                                                                                                              (=
                                                                                                                               (Prims.op_Modulus
                                                                                                                                @x34
                                                                                                                                @x3)
                                                                                                                               @x34))
                                                                                                                             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(202,17-202,26)
                                                                                                                             (Valid
                                                                                                                              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(202,17-202,26)
                                                                                                                              (ApplyTT
                                                                                                                               @x35
                                                                                                                               @x39)))
                                                                                                                            :qid
                                                                                                                             @query.61))))
                                                                                                                        :qid
                                                                                                                         @query.60))))
                                                                                                                    :qid
                                                                                                                     @query.59))))
                                                                                                                :qid
                                                                                                                 @query.58))))
                                                                                                            :qid
                                                                                                             @query.56))))
                                                                                                        :qid
                                                                                                         @query.52))
                                                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                      (forall
                                                                                                        ((@x34
                                                                                                          Term))
                                                                                                       (! (implies
                                                                                                         (HasType
                                                                                                          @x34
                                                                                                          (Tm_arrow_f752d866506105048b8610572c8322e7
                                                                                                           @x3
                                                                                                           uu___744
                                                                                                           @x0
                                                                                                           @x33
                                                                                                           @x31))
                                                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                         (and
                                                                                                          (implies
                                                                                                           ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                           (>
                                                                                                            (BoxInt_proj_0
                                                                                                             @x3)
                                                                                                            (BoxInt_proj_0
                                                                                                             (BoxInt
                                                                                                              0)))
                                                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                           (or
                                                                                                            label_47
                                                                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                            (>=
                                                                                                             (BoxInt_proj_0
                                                                                                              @x3)
                                                                                                             (BoxInt_proj_0
                                                                                                              (BoxInt
                                                                                                               0)))))
                                                                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                          (forall
                                                                                                            ((@x35
                                                                                                              Term))
                                                                                                           (! (implies
                                                                                                             (and
                                                                                                              (HasType
                                                                                                               @x35
                                                                                                               Prims.pos)
                                                                                                              ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                              (=
                                                                                                               @x3
                                                                                                               @x35))
                                                                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                             (forall
                                                                                                               ((@x36
                                                                                                                 Term))
                                                                                                              (! (implies
                                                                                                                (and
                                                                                                                 (HasType
                                                                                                                  @x36
                                                                                                                  (FStar.IntegerIntervals.interval_type
                                                                                                                   (BoxInt
                                                                                                                    0)
                                                                                                                   @x3))
                                                                                                                 ;; def=FStar.IntegerIntervals.fst(38,27-38,44); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                 (=
                                                                                                                  (FStar.IntegerIntervals.under
                                                                                                                   @x3)
                                                                                                                  @x36))
                                                                                                                ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                (forall
                                                                                                                  ((@x37
                                                                                                                    Term))
                                                                                                                 (! (implies
                                                                                                                   (and
                                                                                                                    (HasType
                                                                                                                     @x37
                                                                                                                     (FStar.IntegerIntervals.interval_type
                                                                                                                      (BoxInt
                                                                                                                       0)
                                                                                                                      @x3))
                                                                                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                    (=
                                                                                                                     @x37
                                                                                                                     (FStar.IntegerIntervals.under
                                                                                                                      @x3))
                                                                                                                    ;; def=FStar.Classical.fsti(196,19-196,20); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                    (=
                                                                                                                     (FStar.IntegerIntervals.under
                                                                                                                      @x3)
                                                                                                                     @x37))
                                                                                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                   (and
                                                                                                                    (implies
                                                                                                                     ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                     (>
                                                                                                                      (BoxInt_proj_0
                                                                                                                       @x3)
                                                                                                                      (BoxInt_proj_0
                                                                                                                       (BoxInt
                                                                                                                        0)))
                                                                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,22-200,23)
                                                                                                                     (or
                                                                                                                      label_48
                                                                                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                      (>=
                                                                                                                       (BoxInt_proj_0
                                                                                                                        @x3)
                                                                                                                       (BoxInt_proj_0
                                                                                                                        (BoxInt
                                                                                                                         0)))))
                                                                                                                    ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                    (forall
                                                                                                                      ((@x38
                                                                                                                        Term))
                                                                                                                     (! (implies
                                                                                                                       (HasType
                                                                                                                        @x38
                                                                                                                        (FStar.IntegerIntervals.under
                                                                                                                         @x3))
                                                                                                                       ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                       (and
                                                                                                                        (implies
                                                                                                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                         (BoxBool_proj_0
                                                                                                                          (FStar.IntegerIntervals.interval_condition
                                                                                                                           (BoxInt
                                                                                                                            0)
                                                                                                                           @x3
                                                                                                                           @x38))
                                                                                                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                         (and
                                                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                                          (or
                                                                                                                           label_49
                                                                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                           (>=
                                                                                                                            (BoxInt_proj_0
                                                                                                                             @x38)
                                                                                                                            (BoxInt_proj_0
                                                                                                                             (BoxInt
                                                                                                                              0))))
                                                                                                                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,49-200,51)
                                                                                                                          (or
                                                                                                                           label_50
                                                                                                                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                           (<
                                                                                                                            (BoxInt_proj_0
                                                                                                                             @x38)
                                                                                                                            (BoxInt_proj_0
                                                                                                                             (FStar.Seq.Base.length
                                                                                                                              uu___744
                                                                                                                              @x0
                                                                                                                              @x33))))))
                                                                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                        (forall
                                                                                                                          ((@x39
                                                                                                                            Term))
                                                                                                                         (! (implies
                                                                                                                           (and
                                                                                                                            (HasType
                                                                                                                             @x39
                                                                                                                             (FStar.IntegerIntervals.under
                                                                                                                              @x3))
                                                                                                                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                            (=
                                                                                                                             @x38
                                                                                                                             @x39))
                                                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                           (forall
                                                                                                                             ((@x40
                                                                                                                               Term))
                                                                                                                            (! (implies
                                                                                                                              (and
                                                                                                                               (HasType
                                                                                                                                @x40
                                                                                                                                @x0)
                                                                                                                               ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                               (=
                                                                                                                                (FStar.Seq.Base.index
                                                                                                                                 uu___744
                                                                                                                                 @x0
                                                                                                                                 @x33
                                                                                                                                 @x38)
                                                                                                                                @x40)
                                                                                                                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                               (BoxBool_proj_0
                                                                                                                                (FStar.IntegerIntervals.interval_condition
                                                                                                                                 (BoxInt
                                                                                                                                  0)
                                                                                                                                 @x3
                                                                                                                                 @x38)))
                                                                                                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                              (and
                                                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                               (or
                                                                                                                                label_51
                                                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                                (>=
                                                                                                                                 (BoxInt_proj_0
                                                                                                                                  @x38)
                                                                                                                                 (BoxInt_proj_0
                                                                                                                                  (BoxInt
                                                                                                                                   0))))
                                                                                                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(200,69-200,71)
                                                                                                                               (or
                                                                                                                                label_52
                                                                                                                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(203,29-203,32)
                                                                                                                                (<
                                                                                                                                 (BoxInt_proj_0
                                                                                                                                  @x38)
                                                                                                                                 (BoxInt_proj_0
                                                                                                                                  (FStar.Seq.Base.length
                                                                                                                                   uu___744
                                                                                                                                   @x0
                                                                                                                                   @x31))))))
                                                                                                                             :qid
                                                                                                                              @query.68)))
                                                                                                                          :qid
                                                                                                                           @query.67))))
                                                                                                                      :qid
                                                                                                                       @query.66))
                                                                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                    (forall
                                                                                                                      ((@x38
                                                                                                                        Term))
                                                                                                                     (! (implies
                                                                                                                       (and
                                                                                                                        (HasType
                                                                                                                         @x38
                                                                                                                         (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992
                                                                                                                          @x3))
                                                                                                                        ;; def=FStar.Classical.fsti(196,30-196,31); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                        (=
                                                                                                                         (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7
                                                                                                                          @x3
                                                                                                                          uu___744
                                                                                                                          @x0
                                                                                                                          @x33
                                                                                                                          @x31)
                                                                                                                         @x38))
                                                                                                                       ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(203,16-203,28)
                                                                                                                       (forall
                                                                                                                         ((@x39
                                                                                                                           Term))
                                                                                                                        (! (implies
                                                                                                                          (and
                                                                                                                           (HasType
                                                                                                                            @x39
                                                                                                                            Prims.unit)
                                                                                                                           ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Matrix.fst(203,16-203,28)
                                                                                                                           (forall
                                                                                                                             ((@x40
                                                                                                                               Term))
                                                                                                                            (! (implies
                                                                                                                              (HasType
                                                                                                                               @x40
                                                                                                                               (FStar.IntegerIntervals.under
                                                                                                                                @x3))
                                                                                                                              ;; def=FStar.Matrix.fst(200,33-200,72); use=FStar.Matrix.fst(203,16-203,28)
                                                                                                                              (=
                                                                                                                               (FStar.Seq.Base.index
                                                                                                                                uu___744
                                                                                                                                @x0
                                                                                                                                @x33
                                                                                                                                @x40)
                                                                                                                               (FStar.Seq.Base.index
                                                                                                                                uu___744
                                                                                                                                @x0
                                                                                                                                @x31
                                                                                                                                @x40)))
                                                                                                                             :qid
                                                                                                                              @query.71)))
                                                                                                                          ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(204,6-204,19)
                                                                                                                          (and
                                                                                                                           ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(204,6-204,19)
                                                                                                                           (or
                                                                                                                            label_53
                                                                                                                            ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(204,6-204,19)
                                                                                                                            (Valid
                                                                                                                             ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(204,6-204,19)
                                                                                                                             (FStar.Seq.Base.equal
                                                                                                                              uu___744
                                                                                                                              @x0
                                                                                                                              @x31
                                                                                                                              @x33)))
                                                                                                                           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(204,6-204,19)
                                                                                                                           (forall
                                                                                                                             ((@x40
                                                                                                                               Term))
                                                                                                                            (! (implies
                                                                                                                              (and
                                                                                                                               (HasType
                                                                                                                                @x40
                                                                                                                                Prims.unit)
                                                                                                                               ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Matrix.fst(204,6-204,19)
                                                                                                                               (=
                                                                                                                                @x31
                                                                                                                                @x33))
                                                                                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                              (and
                                                                                                                               (implies
                                                                                                                                ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(205,42-205,43)
                                                                                                                                (and
                                                                                                                                 ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(205,42-205,43)
                                                                                                                                 (>
                                                                                                                                  (BoxInt_proj_0
                                                                                                                                   @x6)
                                                                                                                                  (BoxInt_proj_0
                                                                                                                                   (BoxInt
                                                                                                                                    0)))
                                                                                                                                 ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(205,42-205,43)
                                                                                                                                 (=
                                                                                                                                  @x6
                                                                                                                                  (BoxInt
                                                                                                                                   1)))
                                                                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,42-205,43)
                                                                                                                                (or
                                                                                                                                 label_54
                                                                                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,42-205,43)
                                                                                                                                 (>=
                                                                                                                                  (BoxInt_proj_0
                                                                                                                                   @x6)
                                                                                                                                  (BoxInt_proj_0
                                                                                                                                   (BoxInt
                                                                                                                                    0)))))
                                                                                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                               (forall
                                                                                                                                 ((@x41
                                                                                                                                   Term))
                                                                                                                                (! (implies
                                                                                                                                  (and
                                                                                                                                   (HasType
                                                                                                                                    @x41
                                                                                                                                    Tm_refine_99e5e20f053b7e22496b84212ea6682b)
                                                                                                                                   ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                   (=
                                                                                                                                    @x6
                                                                                                                                    @x41))
                                                                                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                  (and
                                                                                                                                   (implies
                                                                                                                                    ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                    (and
                                                                                                                                     ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                     (>
                                                                                                                                      (BoxInt_proj_0
                                                                                                                                       @x6)
                                                                                                                                      (BoxInt_proj_0
                                                                                                                                       (BoxInt
                                                                                                                                        0)))
                                                                                                                                     ;; def=FStar.Matrix.fst(191,105-191,108); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                     (=
                                                                                                                                      @x6
                                                                                                                                      (BoxInt
                                                                                                                                       1)))
                                                                                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,58-205,59)
                                                                                                                                    (or
                                                                                                                                     label_55
                                                                                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                     (>=
                                                                                                                                      (BoxInt_proj_0
                                                                                                                                       @x6)
                                                                                                                                      (BoxInt_proj_0
                                                                                                                                       (BoxInt
                                                                                                                                        0)))))
                                                                                                                                   ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                   (forall
                                                                                                                                     ((@x42
                                                                                                                                       Term))
                                                                                                                                    (! (implies
                                                                                                                                      (and
                                                                                                                                       (HasType
                                                                                                                                        @x42
                                                                                                                                        (Tm_refine_c1424615841f28cac7fc34e92b7ff33c
                                                                                                                                         @x6))
                                                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                       (>=
                                                                                                                                        (BoxInt_proj_0
                                                                                                                                         @x42)
                                                                                                                                        (BoxInt_proj_0
                                                                                                                                         (BoxInt
                                                                                                                                          0)))
                                                                                                                                       ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                       (<
                                                                                                                                        (BoxInt_proj_0
                                                                                                                                         @x42)
                                                                                                                                        (BoxInt_proj_0
                                                                                                                                         @x6)))
                                                                                                                                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(205,52-205,59)
                                                                                                                                      (or
                                                                                                                                       label_56
                                                                                                                                       ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                       (BoxBool_proj_0
                                                                                                                                        (FStar.IntegerIntervals.interval_condition
                                                                                                                                         (BoxInt
                                                                                                                                          0)
                                                                                                                                         @x6
                                                                                                                                         @x42))))
                                                                                                                                     :qid
                                                                                                                                      @query.74))
                                                                                                                                   ;; def=FStar.Matrix.fst(195,3-206,38); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                   (forall
                                                                                                                                     ((@x42
                                                                                                                                       Term))
                                                                                                                                    (! (implies
                                                                                                                                      (HasType
                                                                                                                                       @x42
                                                                                                                                       (FStar.IntegerIntervals.under
                                                                                                                                        @x6))
                                                                                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                      (and
                                                                                                                                       (implies
                                                                                                                                        ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(205,90-205,91)
                                                                                                                                        (>
                                                                                                                                         (BoxInt_proj_0
                                                                                                                                          @x3)
                                                                                                                                         (BoxInt_proj_0
                                                                                                                                          (BoxInt
                                                                                                                                           0)))
                                                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,90-205,91)
                                                                                                                                        (or
                                                                                                                                         label_57
                                                                                                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,90-205,91)
                                                                                                                                         (>=
                                                                                                                                          (BoxInt_proj_0
                                                                                                                                           @x3)
                                                                                                                                          (BoxInt_proj_0
                                                                                                                                           (BoxInt
                                                                                                                                            0)))))
                                                                                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                       (forall
                                                                                                                                         ((@x43
                                                                                                                                           Term))
                                                                                                                                        (! (implies
                                                                                                                                          (and
                                                                                                                                           (HasType
                                                                                                                                            @x43
                                                                                                                                            Prims.pos)
                                                                                                                                           ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                           (=
                                                                                                                                            @x3
                                                                                                                                            @x43))
                                                                                                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                          (and
                                                                                                                                           (implies
                                                                                                                                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(205,103-205,104)
                                                                                                                                            (BoxBool_proj_0
                                                                                                                                             (FStar.IntegerIntervals.interval_condition
                                                                                                                                              (BoxInt
                                                                                                                                               0)
                                                                                                                                              @x6
                                                                                                                                              @x42))
                                                                                                                                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(205,103-205,104)
                                                                                                                                            (or
                                                                                                                                             label_58
                                                                                                                                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(205,103-205,104)
                                                                                                                                             (BoxBool_proj_0
                                                                                                                                              (FStar.IntegerIntervals.interval_condition
                                                                                                                                               (BoxInt
                                                                                                                                                0)
                                                                                                                                               @x2
                                                                                                                                               @x42))))
                                                                                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                           (forall
                                                                                                                                             ((@x44
                                                                                                                                               Term))
                                                                                                                                            (! (implies
                                                                                                                                              (and
                                                                                                                                               (HasType
                                                                                                                                                @x44
                                                                                                                                                (FStar.IntegerIntervals.under
                                                                                                                                                 @x6))
                                                                                                                                               ;; def=FStar.Matrix.fst(205,64-205,106); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                               (=
                                                                                                                                                @x42
                                                                                                                                                @x44))
                                                                                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(205,64-205,106)
                                                                                                                                              (forall
                                                                                                                                                ((@x45
                                                                                                                                                  Term))
                                                                                                                                               (! (implies
                                                                                                                                                 (and
                                                                                                                                                  (HasType
                                                                                                                                                   @x45
                                                                                                                                                   (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
                                                                                                                                                    @x3
                                                                                                                                                    @x0
                                                                                                                                                    uu___744))
                                                                                                                                                  ;; def=FStar.Seq.Base.fsti(39,33-39,82); use=FStar.Matrix.fst(205,85-205,105)
                                                                                                                                                  (=
                                                                                                                                                   (ApplyTT
                                                                                                                                                    @x5
                                                                                                                                                    @x42)
                                                                                                                                                   @x45))
                                                                                                                                                 ;; def=FStar.Matrix.fst(205,92-205,105); use=FStar.Matrix.fst(205,92-205,105)
                                                                                                                                                 (forall
                                                                                                                                                   ((@x46
                                                                                                                                                     Term))
                                                                                                                                                  (! (implies
                                                                                                                                                    (and
                                                                                                                                                     (HasType
                                                                                                                                                      @x46
                                                                                                                                                      Prims.int)
                                                                                                                                                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(205,92-205,105)
                                                                                                                                                     (>=
                                                                                                                                                      (BoxInt_proj_0
                                                                                                                                                       @x46)
                                                                                                                                                      (BoxInt_proj_0
                                                                                                                                                       (BoxInt
                                                                                                                                                        0)))
                                                                                                                                                     ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(205,92-205,105)
                                                                                                                                                     (<
                                                                                                                                                      (BoxInt_proj_0
                                                                                                                                                       @x46)
                                                                                                                                                      (BoxInt_proj_0
                                                                                                                                                       @x3)))
                                                                                                                                                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(205,92-205,105)
                                                                                                                                                    (or
                                                                                                                                                     label_59
                                                                                                                                                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(205,92-205,105)
                                                                                                                                                     (BoxBool_proj_0
                                                                                                                                                      (FStar.IntegerIntervals.interval_condition
                                                                                                                                                       (BoxInt
                                                                                                                                                        0)
                                                                                                                                                       @x3
                                                                                                                                                       @x46))))
                                                                                                                                                   :qid
                                                                                                                                                    @query.79)))
                                                                                                                                                :qid
                                                                                                                                                 @query.78)))
                                                                                                                                             :qid
                                                                                                                                              @query.77))))
                                                                                                                                         :qid
                                                                                                                                          @query.76))))
                                                                                                                                     :qid
                                                                                                                                      @query.75))
                                                                                                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                   (forall
                                                                                                                                     ((@x42
                                                                                                                                       Term))
                                                                                                                                    (! (implies
                                                                                                                                      (and
                                                                                                                                       (HasType
                                                                                                                                        @x42
                                                                                                                                        (Tm_arrow_6d76c8e4fc59503348e55fc915188ea1
                                                                                                                                         @x6
                                                                                                                                         @x0
                                                                                                                                         uu___744))
                                                                                                                                       ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                       (=
                                                                                                                                        (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                                                                                         @x6
                                                                                                                                         @x0
                                                                                                                                         uu___744
                                                                                                                                         @x1
                                                                                                                                         @x4
                                                                                                                                         @x3
                                                                                                                                         @x5)
                                                                                                                                        @x42))
                                                                                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                      (forall
                                                                                                                                        ((@x43
                                                                                                                                          Term))
                                                                                                                                       (! (implies
                                                                                                                                         (and
                                                                                                                                          (HasType
                                                                                                                                           @x43
                                                                                                                                           (FStar.Seq.Base.seq
                                                                                                                                            uu___744
                                                                                                                                            @x0))
                                                                                                                                          ;; def=FStar.Seq.Permutation.fsti(72,58-72,59); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                          (=
                                                                                                                                           (FStar.Seq.Base.init
                                                                                                                                            uu___744
                                                                                                                                            @x0
                                                                                                                                            @x6
                                                                                                                                            (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                                                                                             @x6
                                                                                                                                             @x0
                                                                                                                                             uu___744
                                                                                                                                             @x1
                                                                                                                                             @x4
                                                                                                                                             @x3
                                                                                                                                             @x5))
                                                                                                                                           @x43))
                                                                                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                         (forall
                                                                                                                                           ((@x44
                                                                                                                                             Term))
                                                                                                                                          (! (implies
                                                                                                                                            (and
                                                                                                                                             (HasType
                                                                                                                                              @x44
                                                                                                                                              @x0)
                                                                                                                                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,14-24,15); use=FStar.Matrix.fst(195,3-206,38)
                                                                                                                                             (=
                                                                                                                                              (FStar.Seq.Permutation.foldm_snoc
                                                                                                                                               uu___744
                                                                                                                                               @x0
                                                                                                                                               @x1
                                                                                                                                               @x4
                                                                                                                                               (FStar.Seq.Base.init
                                                                                                                                                uu___744
                                                                                                                                                @x0
                                                                                                                                                @x6
                                                                                                                                                (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                                                                                                 @x6
                                                                                                                                                 @x0
                                                                                                                                                 uu___744
                                                                                                                                                 @x1
                                                                                                                                                 @x4
                                                                                                                                                 @x3
                                                                                                                                                 @x5)))
                                                                                                                                              @x44))
                                                                                                                                            ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                            (and
                                                                                                                                             ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                             (or
                                                                                                                                              label_60
                                                                                                                                              ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                              (Valid
                                                                                                                                               ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,44-24,54); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                               (ApplyTT
                                                                                                                                                (ApplyTT
                                                                                                                                                 (ApplyTT
                                                                                                                                                  (ApplyTT
                                                                                                                                                   (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                                                    uu___744)
                                                                                                                                                   @x0)
                                                                                                                                                  @x1)
                                                                                                                                                 (FStar.Seq.Permutation.foldm_snoc
                                                                                                                                                  uu___744
                                                                                                                                                  @x0
                                                                                                                                                  @x1
                                                                                                                                                  @x4
                                                                                                                                                  (FStar.Seq.Base.init
                                                                                                                                                   uu___744
                                                                                                                                                   @x0
                                                                                                                                                   @x6
                                                                                                                                                   (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                                                                                                    @x6
                                                                                                                                                    @x0
                                                                                                                                                    uu___744
                                                                                                                                                    @x1
                                                                                                                                                    @x4
                                                                                                                                                    @x3
                                                                                                                                                    @x5))))
                                                                                                                                                (FStar.Seq.Permutation.foldm_snoc
                                                                                                                                                 uu___744
                                                                                                                                                 @x0
                                                                                                                                                 @x1
                                                                                                                                                 @x4
                                                                                                                                                 @x31))))
                                                                                                                                             ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                             (forall
                                                                                                                                               ((@x45
                                                                                                                                                 Term))
                                                                                                                                              (! (implies
                                                                                                                                                (and
                                                                                                                                                 (HasType
                                                                                                                                                  @x45
                                                                                                                                                  Prims.unit)
                                                                                                                                                 ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                                 (Valid
                                                                                                                                                  ;; def=FStar.Algebra.CommMonoid.Equiv.fst(24,65-24,75); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                                  (ApplyTT
                                                                                                                                                   (ApplyTT
                                                                                                                                                    (ApplyTT
                                                                                                                                                     (ApplyTT
                                                                                                                                                      (FStar.Algebra.CommMonoid.Equiv.__proj__EQ__item__eq@tok
                                                                                                                                                       uu___744)
                                                                                                                                                      @x0)
                                                                                                                                                     @x1)
                                                                                                                                                    (FStar.Seq.Permutation.foldm_snoc
                                                                                                                                                     uu___744
                                                                                                                                                     @x0
                                                                                                                                                     @x1
                                                                                                                                                     @x4
                                                                                                                                                     @x31))
                                                                                                                                                   (FStar.Seq.Permutation.foldm_snoc
                                                                                                                                                    uu___744
                                                                                                                                                    @x0
                                                                                                                                                    @x1
                                                                                                                                                    @x4
                                                                                                                                                    (FStar.Seq.Base.init
                                                                                                                                                     uu___744
                                                                                                                                                     @x0
                                                                                                                                                     @x6
                                                                                                                                                     (Tm_abs_0aa604028a233f047f02f948b76ad38a
                                                                                                                                                      @x6
                                                                                                                                                      @x0
                                                                                                                                                      uu___744
                                                                                                                                                      @x1
                                                                                                                                                      @x4
                                                                                                                                                      @x3
                                                                                                                                                      @x5))))))
                                                                                                                                                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                                (Valid
                                                                                                                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(205,6-205,14)
                                                                                                                                                 (ApplyTT
                                                                                                                                                  @x7
                                                                                                                                                  @x45)))
                                                                                                                                               :qid
                                                                                                                                                @query.83))))
                                                                                                                                           :qid
                                                                                                                                            @query.82)))
                                                                                                                                        :qid
                                                                                                                                         @query.81)))
                                                                                                                                     :qid
                                                                                                                                      @query.80))))
                                                                                                                                 :qid
                                                                                                                                  @query.73))))
                                                                                                                             :qid
                                                                                                                              @query.72))))
                                                                                                                         :qid
                                                                                                                          @query.70)))
                                                                                                                      :qid
                                                                                                                       @query.69))))
                                                                                                                  :qid
                                                                                                                   @query.65)))
                                                                                                               :qid
                                                                                                                @query.64)))
                                                                                                            :qid
                                                                                                             @query.63))))
                                                                                                        :qid
                                                                                                         @query.62))))
                                                                                                    :qid
                                                                                                     @query.48)))
                                                                                                 :qid
                                                                                                  @query.47))))
                                                                                             :qid
                                                                                              @query.46)))
                                                                                          :qid
                                                                                           @query.45))))
                                                                                      :qid @query.43)))
                                                                                   :qid @query.42))))
                                                                               :qid @query.41))))
                                                                           :qid @query.40))))
                                                                       :qid @query.39)))
                                                                    :qid @query.38)))
                                                                 :qid @query.37)))
                                                              :qid @query.36))))
                                                          :qid @query.34)))
                                                       :qid @query.33))))
                                                   :qid @query.32))))
                                               :qid @query.31)))
                                            :qid @query.30)))
                                         :qid @query.29))))
                                     :qid @query.22))))
                                 :qid @query.21)))
                              :qid @query.20)))
                           :qid @query.19)))
                        :qid @query.18))))
                    :qid @query.16)))
                 :qid @query.15))))
             :qid @query.14))))
         :qid @query.12))))
     :qid @query)))
  :named @query))
(set-option :rlimit 5000000)
(echo "<initial_stats>")
(echo "<statistics>") (get-info :all-statistics) (echo "</statistics>")
(echo "</initial_stats>")
(echo "<result>")
(check-sat)
(echo "</result>")
(set-option :rlimit 0)
(echo "<reason-unknown>") (get-info :reason-unknown) (echo "</reason-unknown>")
(echo "<labels>")
(echo "label_60")
(echo "label_59")
(echo "label_58")
(echo "label_57")
(echo "label_56")
(echo "label_55")
(echo "label_54")
(echo "label_53")
(echo "label_52")
(echo "label_51")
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

; QUERY ID: (FStar.Matrix.terminal_case_two_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___188 () Universe)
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
; _: under m -> c
(declare-fun Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c (Term Term Universe) Term)
; kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(209,22-209,45); use=FStar.Matrix.fst(209,38-209,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (HasType (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2) (Tm_type @u2))
    :pattern ((HasType (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x0 @x1 @u2) (Tm_type @u2)))
    :qid kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named kinding_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(209,22-209,45); use=FStar.Matrix.fst(209,38-209,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@u4 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x2 @x3 @u4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x2 @x3 @u4)))
    :qid FStar.Matrix_pre_typing_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named FStar.Matrix_pre_typing_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
; interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(209,22-209,45); use=FStar.Matrix.fst(209,38-209,50)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x2 @u3))
     (and
      ;; def=FStar.Matrix.fst(209,22-209,45); use=FStar.Matrix.fst(209,38-209,50)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (FStar.IntegerIntervals.under @x1)) (HasType (ApplyTT @x0 @x4) @x2))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x2 @u3)))
    :qid FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
  :named FStar.Matrix_interpretation_Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(210,4-210,68); use=FStar.Matrix.fst(211,2-211,76)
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


(declare-fun Tm_refine_30e065dbe0218a54892e3a669795eb8c (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Matrix.fst(211,2-211,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_refine_30e065dbe0218a54892e3a669795eb8c @u0 @x1 @x2 @x3)
     (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType
       (Tm_refine_30e065dbe0218a54892e3a669795eb8c @u0 @x1 @x2 @x3)
       (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_30e065dbe0218a54892e3a669795eb8c))
  :named refinement_kinding_Tm_refine_30e065dbe0218a54892e3a669795eb8c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Matrix.fst(211,2-211,76)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_30e065dbe0218a54892e3a669795eb8c @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u2 (FStar.Seq.Base.seq @u2 @x3) @x3))
      ;; def=FStar.Seq.Properties.fsti(365,68-365,93); use=FStar.Matrix.fst(211,2-211,76)
      (=
       (FStar.Seq.Base.init @u2 @x3 @x4 @x5)
       (FStar.Seq.Properties.snoc
        @u2
        @x3
        (FStar.Pervasives.Native.fst @u2 @u2 (FStar.Seq.Base.seq @u2 @x3) @x3 @x1)
        (FStar.Pervasives.Native.snd @u2 @u2 (FStar.Seq.Base.seq @u2 @x3) @x3 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_30e065dbe0218a54892e3a669795eb8c @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_30e065dbe0218a54892e3a669795eb8c))
  :named refinement_interpretation_Tm_refine_30e065dbe0218a54892e3a669795eb8c))
; haseq for Tm_refine_30e065dbe0218a54892e3a669795eb8c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Matrix.fst(211,2-211,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max @u0 @u0) (Tm_refine_30e065dbe0218a54892e3a669795eb8c @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (FStar.Seq.Base.seq @u0 @x1) @x1))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max @u0 @u0) (Tm_refine_30e065dbe0218a54892e3a669795eb8c @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_30e065dbe0218a54892e3a669795eb8c))
  :named haseqTm_refine_30e065dbe0218a54892e3a669795eb8c))






; Encoding query formula : forall (c: Type) (m: Prims.pos) (gen: (_: FStar.IntegerIntervals.under m -> c)).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (m > 0 ==> m >= 0) /\
;       (forall (any_result: Prims.pos).
;           m == any_result ==>
;           (forall (i: Prims.int).
;               i >= 0 /\ i < m ==> FStar.IntegerIntervals.interval_condition 0 m i) /\
;           (forall (any_result: (_: FStar.IntegerIntervals.under m -> c)).
;               gen == any_result ==>
;               (forall (any_result: FStar.Seq.Base.seq c).
;                   FStar.Seq.Base.init m gen == any_result ==>
;                   FStar.Seq.Base.length (FStar.Seq.Base.init m gen) <> 0 /\
;                   (forall (return_val: s: FStar.Seq.Base.seq c {FStar.Seq.Base.length s <> 0}).
;                       return_val == FStar.Seq.Base.init m gen ==>
;                       FStar.Seq.Base.init m gen == return_val ==>
;                       (forall (any_result:
;                           r:
;                           (FStar.Seq.Base.seq c & c)
;                             { FStar.Seq.Base.init m gen ==
;                               FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                 (FStar.Pervasives.Native.snd r) }).
;                           FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init m gen) == any_result ==>
;                           (forall (return_val:
;                               r:
;                               (FStar.Seq.Base.seq c & c)
;                                 { FStar.Seq.Base.init m gen ==
;                                   FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                     (FStar.Pervasives.Native.snd r) }).
;                               return_val == FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init m gen) ==>
;                               FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init m gen) == return_val ==>
;                               (forall (any_result: FStar.Seq.Base.seq c).
;                                   FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init
;                                             m
;                                             gen)) ==
;                                   any_result ==>
;                                   m - 1 >= 0 /\
;                                   (forall (return_val: Prims.nat).
;                                       return_val == m - 1 ==>
;                                       (forall (i: Prims.int).
;                                           i >= 0 /\ i < m - 1 ==>
;                                           FStar.IntegerIntervals.interval_condition 0 m i)))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init m gen)) ==
;           FStar.Seq.Base.init (m - 1) gen ==>
;           p pure_result) ==>
;       (m > 0 ==> m >= 0) /\
;       (forall (any_result: Prims.pos).
;           m == any_result ==>
;           (forall (i: Prims.int).
;               i >= 0 /\ i < m ==> FStar.IntegerIntervals.interval_condition 0 m i) /\
;           (forall (any_result: (_: FStar.IntegerIntervals.under m -> c)).
;               gen == any_result ==>
;               (forall (any_result: FStar.Seq.Base.seq c).
;                   FStar.Seq.Base.init m gen == any_result ==>
;                   FStar.Seq.Base.length (FStar.Seq.Base.init m gen) <> 0 /\
;                   (forall (return_val: s: FStar.Seq.Base.seq c {FStar.Seq.Base.length s <> 0}).
;                       return_val == FStar.Seq.Base.init m gen ==>
;                       FStar.Seq.Base.init m gen == return_val ==>
;                       (forall (any_result:
;                           r:
;                           (FStar.Seq.Base.seq c & c)
;                             { FStar.Seq.Base.init m gen ==
;                               FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                 (FStar.Pervasives.Native.snd r) }).
;                           FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init m gen) == any_result ==>
;                           (forall (return_val:
;                               r:
;                               (FStar.Seq.Base.seq c & c)
;                                 { FStar.Seq.Base.init m gen ==
;                                   FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                     (FStar.Pervasives.Native.snd r) }).
;                               return_val == FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init m gen) ==>
;                               FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init m gen) == return_val ==>
;                               (forall (any_result: FStar.Seq.Base.seq c).
;                                   FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc (FStar.Seq.Base.init
;                                             m
;                                             gen)) ==
;                                   any_result ==>
;                                   m - 1 >= 0 /\
;                                   (forall (return_val: Prims.nat).
;                                       return_val == m - 1 ==>
;                                       (forall (i: Prims.int).
;                                           i >= 0 /\ i < m - 1 ==>
;                                           FStar.IntegerIntervals.interval_condition 0 m i) /\
;                                       (forall (any_result: (_: FStar.IntegerIntervals.under m -> c))
;                                         .
;                                           gen == any_result ==>
;                                           (forall (any_result: FStar.Seq.Base.seq c).
;                                               FStar.Seq.Base.init (m - 1) gen == any_result ==>
;                                               FStar.Seq.Base.equal (FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                         (FStar.Seq.Base.init m gen)))
;                                                 (FStar.Seq.Base.init (m - 1) gen) /\
;                                               (forall (pure_result: Prims.unit).
;                                                   FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                         (FStar.Seq.Base.init m gen)) ==
;                                                   FStar.Seq.Base.init (m - 1) gen ==>
;                                                   p pure_result))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let liat_equals_init’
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
       (HasType @x0 (Tm_type uu___188))
       (HasType @x1 Prims.pos)
       (HasType @x2 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x0 uu___188)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fst(211,2-211,76); use=FStar.Matrix.fst(211,2-211,76)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(211,2-211,76)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(210,39-210,40)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,2-211,76)
             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(211,2-211,76)
               (= @x1 @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
              (and
               ;; def=FStar.Matrix.fst(210,41-210,44); use=FStar.Matrix.fst(211,2-211,76)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.int)
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,2-211,76)
                   (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(211,2-211,76)
                   (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x1)))
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(210,41-210,44)
                  (or
                   label_2
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(211,2-211,76)
                   (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x5))))
                 :qid @query.3))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x0 uu___188))
                   ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(211,2-211,76)
                   (= @x2 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Seq.Base.seq uu___188 @x0))
                      ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Matrix.fst(211,2-211,76)
                      (= (FStar.Seq.Base.init uu___188 @x0 @x1 @x2) @x6))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
                     (and
                      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Matrix.fst(210,30-210,45)
                      (or
                       label_3
                       ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Matrix.fst(211,2-211,76)
                       (not
                        (=
                         (FStar.Seq.Base.length
                          uu___188
                          @x0
                          (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                         (BoxInt 0))))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(211,2-211,76)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (Tm_refine_5d9696350a157477e21b91be2606dfff uu___188 @x0))
                          ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(211,2-211,76)
                          (= @x7 (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                          ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Matrix.fst(211,2-211,76)
                          (= (FStar.Seq.Base.init uu___188 @x0 @x1 @x2) @x7))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType
                              @x8
                              (Tm_refine_30e065dbe0218a54892e3a669795eb8c uu___188 @x0 @x1 @x2))
                             ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Matrix.fst(211,2-211,76)
                             (=
                              (FStar.Seq.Properties.un_snoc
                               uu___188
                               @x0
                               (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                              @x8))
                            ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(211,2-211,76)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x9
                                 (Tm_refine_30e065dbe0218a54892e3a669795eb8c uu___188 @x0 @x1 @x2))
                                ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(211,2-211,76)
                                (=
                                 @x9
                                 (FStar.Seq.Properties.un_snoc
                                  uu___188
                                  @x0
                                  (FStar.Seq.Base.init uu___188 @x0 @x1 @x2)))
                                ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Matrix.fst(211,2-211,76)
                                (=
                                 (FStar.Seq.Properties.un_snoc
                                  uu___188
                                  @x0
                                  (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                                 @x9))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 (FStar.Seq.Base.seq uu___188 @x0))
                                   ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fst(211,2-211,76)
                                   (=
                                    (FStar.Pervasives.Native.fst
                                     uu___188
                                     uu___188
                                     (FStar.Seq.Base.seq uu___188 @x0)
                                     @x0
                                     (FStar.Seq.Properties.un_snoc
                                      uu___188
                                      @x0
                                      (FStar.Seq.Base.init uu___188 @x0 @x1 @x2)))
                                    @x10))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
                                  (and
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(210,58-210,63)
                                   (or
                                    label_4
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,2-211,76)
                                    (>=
                                     (BoxInt_proj_0 (Prims.op_Subtraction @x1 (BoxInt 1)))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(211,2-211,76)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.nat)
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(211,2-211,76)
                                       (= @x11 (Prims.op_Subtraction @x1 (BoxInt 1))))
                                      ;; def=FStar.Matrix.fst(210,64-210,67); use=FStar.Matrix.fst(211,2-211,76)
                                      (forall ((@x12 Term))
                                       (! (implies
                                         (and
                                          (HasType @x12 Prims.int)
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,2-211,76)
                                          (>= (BoxInt_proj_0 @x12) (BoxInt_proj_0 (BoxInt 0)))
                                          ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(211,2-211,76)
                                          (<
                                           (BoxInt_proj_0 @x12)
                                           (BoxInt_proj_0 (Prims.op_Subtraction @x1 (BoxInt 1)))))
                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(210,64-210,67)
                                         (or
                                          label_5
                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(211,2-211,76)
                                          (BoxBool_proj_0
                                           (FStar.IntegerIntervals.interval_condition
                                            (BoxInt 0)
                                            @x1
                                            @x12))))
                                        :qid @query.11)))
                                     :qid @query.10))))
                                 :qid @query.9)))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6))))
                    :qid @query.5)))
                 :qid @query.4))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(211,2-211,76)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_6 (HasType @x4 Prims.unit))
               ;; def=FStar.Matrix.fst(210,10-210,68); use=FStar.Matrix.fst(211,2-211,76)
               (or
                label_7
                ;; def=FStar.Matrix.fst(210,10-210,68); use=FStar.Matrix.fst(211,2-211,76)
                (=
                 (FStar.Pervasives.Native.fst
                  uu___188
                  uu___188
                  (FStar.Seq.Base.seq uu___188 @x0)
                  @x0
                  (FStar.Seq.Properties.un_snoc
                   uu___188
                   @x0
                   (FStar.Seq.Base.init uu___188 @x0 @x1 @x2)))
                 (FStar.Seq.Base.init uu___188 @x0 (Prims.op_Subtraction @x1 (BoxInt 1)) @x2))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(211,2-211,76)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(211,2-211,76)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(211,2-211,76)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(211,2-211,76)
                (ApplyTT @x3 @x4)))
             :qid @query.13)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(211,48-211,49)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,48-211,49)
            (or
             label_8
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,48-211,49)
             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.Seq.Base.fsti(39,43-39,46); use=FStar.Matrix.fst(211,2-211,76)
               (= @x1 @x4))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
              (and
               ;; def=FStar.Matrix.fst(211,50-211,53); use=FStar.Matrix.fst(211,50-211,53)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Prims.int)
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,50-211,53)
                   (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(211,50-211,53)
                   (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x1)))
                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(211,50-211,53)
                  (or
                   label_9
                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(211,50-211,53)
                   (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x5))))
                 :qid @query.15))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c @x1 @x0 uu___188))
                   ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(211,2-211,76)
                   (= @x2 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Seq.Base.seq uu___188 @x0))
                      ;; def=FStar.Seq.Properties.fsti(365,22-365,46); use=FStar.Matrix.fst(211,31-211,54)
                      (= (FStar.Seq.Base.init uu___188 @x0 @x1 @x2) @x6))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
                     (and
                      ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Matrix.fst(211,39-211,54)
                      (or
                       label_10
                       ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Matrix.fst(211,39-211,54)
                       (not
                        (=
                         (FStar.Seq.Base.length
                          uu___188
                          @x0
                          (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                         (BoxInt 0))))
                      ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(211,2-211,76)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (Tm_refine_5d9696350a157477e21b91be2606dfff uu___188 @x0))
                          ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(211,2-211,76)
                          (= @x7 (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                          ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Matrix.fst(211,2-211,76)
                          (= (FStar.Seq.Base.init uu___188 @x0 @x1 @x2) @x7))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType
                              @x8
                              (Tm_refine_30e065dbe0218a54892e3a669795eb8c uu___188 @x0 @x1 @x2))
                             ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Matrix.fst(211,24-211,55)
                             (=
                              (FStar.Seq.Properties.un_snoc
                               uu___188
                               @x0
                               (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                              @x8))
                            ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(211,2-211,76)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x9
                                 (Tm_refine_30e065dbe0218a54892e3a669795eb8c uu___188 @x0 @x1 @x2))
                                ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(211,2-211,76)
                                (=
                                 @x9
                                 (FStar.Seq.Properties.un_snoc
                                  uu___188
                                  @x0
                                  (FStar.Seq.Base.init uu___188 @x0 @x1 @x2)))
                                ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Matrix.fst(211,2-211,76)
                                (=
                                 (FStar.Seq.Properties.un_snoc
                                  uu___188
                                  @x0
                                  (FStar.Seq.Base.init uu___188 @x0 @x1 @x2))
                                 @x9))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 (FStar.Seq.Base.seq uu___188 @x0))
                                   ;; def=FStar.Seq.Base.fsti(187,30-187,32); use=FStar.Matrix.fst(211,2-211,76)
                                   (=
                                    (FStar.Pervasives.Native.fst
                                     uu___188
                                     uu___188
                                     (FStar.Seq.Base.seq uu___188 @x0)
                                     @x0
                                     (FStar.Seq.Properties.un_snoc
                                      uu___188
                                      @x0
                                      (FStar.Seq.Base.init uu___188 @x0 @x1 @x2)))
                                    @x10))
                                  ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
                                  (and
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,66-211,71)
                                   (or
                                    label_11
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,66-211,71)
                                    (>=
                                     (BoxInt_proj_0 (Prims.op_Subtraction @x1 (BoxInt 1)))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(211,2-211,76)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.nat)
                                       ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(211,2-211,76)
                                       (= @x11 (Prims.op_Subtraction @x1 (BoxInt 1))))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(211,2-211,76)
                                      (and
                                       ;; def=FStar.Matrix.fst(211,72-211,75); use=FStar.Matrix.fst(211,72-211,75)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType @x12 Prims.int)
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,72-211,75)
                                           (>= (BoxInt_proj_0 @x12) (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=FStar.Seq.Base.fsti(39,73-39,80); use=FStar.Matrix.fst(211,72-211,75)
                                           (<
                                            (BoxInt_proj_0 @x12)
                                            (BoxInt_proj_0 (Prims.op_Subtraction @x1 (BoxInt 1)))))
                                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(211,72-211,75)
                                          (or
                                           label_12
                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(211,72-211,75)
                                           (BoxBool_proj_0
                                            (FStar.IntegerIntervals.interval_condition
                                             (BoxInt 0)
                                             @x1
                                             @x12))))
                                         :qid @query.23))
                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x12
                                            (Tm_arrow_7b78a134b3e9e8d98968a36e38b1110c
                                             @x1
                                             @x0
                                             uu___188))
                                           ;; def=FStar.Seq.Base.fsti(39,54-39,62); use=FStar.Matrix.fst(211,2-211,76)
                                           (= @x2 @x12))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(211,2-211,76)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (and
                                              (HasType @x13 (FStar.Seq.Base.seq uu___188 @x0))
                                              ;; def=FStar.Seq.Base.fsti(187,42-187,44); use=FStar.Matrix.fst(211,2-211,76)
                                              (=
                                               (FStar.Seq.Base.init
                                                uu___188
                                                @x0
                                                (Prims.op_Subtraction @x1 (BoxInt 1))
                                                @x2)
                                               @x13))
                                             ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(211,5-211,18)
                                             (and
                                              ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(211,5-211,18)
                                              (or
                                               label_13
                                               ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(211,5-211,18)
                                               (Valid
                                                ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(211,5-211,18)
                                                (FStar.Seq.Base.equal
                                                 uu___188
                                                 @x0
                                                 (FStar.Pervasives.Native.fst
                                                  uu___188
                                                  uu___188
                                                  (FStar.Seq.Base.seq uu___188 @x0)
                                                  @x0
                                                  (FStar.Seq.Properties.un_snoc
                                                   uu___188
                                                   @x0
                                                   (FStar.Seq.Base.init uu___188 @x0 @x1 @x2)))
                                                 (FStar.Seq.Base.init
                                                  uu___188
                                                  @x0
                                                  (Prims.op_Subtraction @x1 (BoxInt 1))
                                                  @x2))))
                                              ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(211,5-211,18)
                                              (forall ((@x14 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x14 Prims.unit)
                                                  ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Matrix.fst(211,5-211,18)
                                                  (=
                                                   (FStar.Pervasives.Native.fst
                                                    uu___188
                                                    uu___188
                                                    (FStar.Seq.Base.seq uu___188 @x0)
                                                    @x0
                                                    (FStar.Seq.Properties.un_snoc
                                                     uu___188
                                                     @x0
                                                     (FStar.Seq.Base.init uu___188 @x0 @x1 @x2)))
                                                   (FStar.Seq.Base.init
                                                    uu___188
                                                    @x0
                                                    (Prims.op_Subtraction @x1 (BoxInt 1))
                                                    @x2)))
                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(211,5-211,18)
                                                 (Valid
                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(211,5-211,18)
                                                  (ApplyTT @x3 @x14)))
                                                :qid @query.26))))
                                            :qid @query.25)))
                                         :qid @query.24))))
                                     :qid @query.22))))
                                 :qid @query.21)))
                              :qid @query.20)))
                           :qid @query.19)))
                        :qid @query.18))))
                    :qid @query.17)))
                 :qid @query.16))))
             :qid @query.14))))
         :qid @query.12))))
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

; QUERY ID: (FStar.Matrix.liat_equals_init, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___188 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (c: Type) (m: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *) m > 0 ==> m >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let liat_equals_init’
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
       (HasType @x0 (Tm_type uu___188))
       (HasType @x1 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(211,2-211,76)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(209,44-209,45)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(211,2-211,76)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.liat_equals_init, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (j: FStar.IntegerIntervals.under n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). j + (m - 1) * n < m * n ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let math_aux’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(213,67-213,69)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Matrix.fst(213,45-213,64); use=FStar.Matrix.fst(213,67-213,69)
              (or
               label_2
               ;; def=FStar.Matrix.fst(213,45-213,64); use=FStar.Matrix.fst(213,67-213,69)
               (<
                (BoxInt_proj_0
                 (Prims.op_Addition @x2 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1)))
                (BoxInt_proj_0 (Prims.op_Star @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(213,67-213,69)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(213,67-213,69)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(213,67-213,69)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(213,67-213,69)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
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

; QUERY ID: (FStar.Matrix.math_aux, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let math_aux’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(213,67-213,69)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(213,34-213,35)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(213,67-213,69)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.math_aux, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.Matrix.fst(215,41-215,75); use=FStar.Matrix.fst(217,2-218,27)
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
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (j: FStar.IntegerIntervals.under n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: FStar.IntegerIntervals.interval_type 0 n).
;               FStar.IntegerIntervals.under n == any_result ==>
;               (forall (return_val: FStar.IntegerIntervals.interval_type 0 n).
;                   return_val == FStar.IntegerIntervals.under n ==>
;                   FStar.IntegerIntervals.under n == return_val ==>
;                   FStar.IntegerIntervals.interval_condition 0 (m * n) (j + (m - 1) * n))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.get_j m n (j + (m - 1) * n) == j ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (j + (m - 1) * n) % n = j % n ==>
;           (FStar.IntegerIntervals.interval_condition 0 n j ==> j >= 0) /\
;           (forall (any_result: FStar.IntegerIntervals.under n).
;               j == any_result ==>
;               j < n /\ (forall (pure_result: Prims.unit). j % n == j ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let math_aux_2’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fst(217,2-218,27); use=FStar.Matrix.fst(217,2-218,27)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(217,2-218,27)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(217,2-218,27)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(215,56-215,57)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(217,2-218,27)
             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(217,2-218,27)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.pos)
               ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fst(217,2-218,27)
               (= @x1 @x4))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(217,2-218,27)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
                  ;; def=FStar.IntegerIntervals.fst(38,27-38,44); use=FStar.Matrix.fst(217,2-218,27)
                  (= (FStar.IntegerIntervals.under @x1) @x5))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(217,2-218,27)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(217,2-218,27)
                     (= @x6 (FStar.IntegerIntervals.under @x1))
                     ;; def=Prims.fst(160,31-160,32); use=FStar.Matrix.fst(217,2-218,27)
                     (= (FStar.IntegerIntervals.under @x1) @x6))
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(215,58-215,69)
                    (or
                     label_2
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(217,2-218,27)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       (BoxInt 0)
                       (Prims.op_Star @x0 @x1)
                       (Prims.op_Addition
                        @x2
                        (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))))))
                   :qid @query.4)))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(217,2-218,27)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_3 (HasType @x4 Prims.unit))
               ;; def=FStar.Matrix.fst(215,47-215,75); use=FStar.Matrix.fst(217,2-218,27)
               (or
                label_4
                ;; def=FStar.Matrix.fst(215,47-215,75); use=FStar.Matrix.fst(217,2-218,27)
                (=
                 (FStar.Matrix.get_j
                  @x0
                  @x1
                  (Prims.op_Addition @x2 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1)))
                 @x2)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(217,2-218,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(217,2-218,27)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(217,2-218,27)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(217,2-218,27)
                (ApplyTT @x3 @x4)))
             :qid @query.6)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(217,14-217,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.Math.Lemmas.fsti(328,58-328,83); use=FStar.Matrix.fst(217,14-217,35)
              (=
               (Prims.op_Modulus
                (Prims.op_Addition @x2 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))
                @x1)
               (Prims.op_Modulus @x2 @x1)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(217,2-218,27)
             (and
              (implies
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(218,24-218,25)
               (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x2))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(218,24-218,25)
               (or
                label_5
                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(218,24-218,25)
                (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(217,2-218,27)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.IntegerIntervals.under @x1))
                  ;; def=FStar.Math.Lemmas.fsti(187,15-187,16); use=FStar.Matrix.fst(217,2-218,27)
                  (= @x2 @x5))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(218,14-218,23)
                 (and
                  ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=FStar.Matrix.fst(218,14-218,23)
                  (or
                   label_6
                   ;; def=FStar.Math.Lemmas.fsti(187,48-187,53); use=FStar.Matrix.fst(218,14-218,23)
                   (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(218,14-218,23)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Math.Lemmas.fsti(187,64-187,74); use=FStar.Matrix.fst(218,14-218,23)
                      (= (Prims.op_Modulus @x2 @x1) @x2))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(218,14-218,23)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(218,14-218,23)
                      (ApplyTT @x3 @x6)))
                    :qid @query.9))))
                :qid @query.8))))
            :qid @query.7)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Matrix.math_aux_2, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let math_aux_2’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(217,2-218,27)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(215,36-215,37)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(217,2-218,27)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.math_aux_2, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.Matrix.fst(220,41-220,79); use=FStar.Matrix.fst(222,2-223,27)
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
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (j: FStar.IntegerIntervals.under n).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       FStar.IntegerIntervals.interval_condition 0 (m * n) (j + (m - 1) * n)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.Matrix.get_i m n (j + (m - 1) * n) == m - 1 ==> p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           (j + (m - 1) * n) / n = j / n + (m - 1) ==>
;           (FStar.IntegerIntervals.interval_condition 0 n j ==> j >= 0) /\
;           (forall (any_result: FStar.IntegerIntervals.under n).
;               j == any_result ==>
;               j < n /\ (forall (pure_result: Prims.unit). j / n == 0 ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let math_aux_3’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fst(222,2-223,27); use=FStar.Matrix.fst(222,2-223,27)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(220,58-220,69)
          (or
           label_1
           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(222,2-223,27)
           (BoxBool_proj_0
            (FStar.IntegerIntervals.interval_condition
             (BoxInt 0)
             (Prims.op_Star @x0 @x1)
             (Prims.op_Addition @x2 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(222,2-223,27)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=FStar.Matrix.fst(220,47-220,79); use=FStar.Matrix.fst(222,2-223,27)
               (or
                label_3
                ;; def=FStar.Matrix.fst(220,47-220,79); use=FStar.Matrix.fst(222,2-223,27)
                (=
                 (FStar.Matrix.get_i
                  @x0
                  @x1
                  (Prims.op_Addition @x2 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1)))
                 (Prims.op_Subtraction @x0 (BoxInt 1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(222,2-223,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(222,2-223,27)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(222,2-223,27)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(222,2-223,27)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(222,14-222,37)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=FStar.Math.Lemmas.fsti(312,8-312,39); use=FStar.Matrix.fst(222,14-222,37)
              (=
               (Prims.op_Division
                (Prims.op_Addition @x2 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))
                @x1)
               (Prims.op_Addition (Prims.op_Division @x2 @x1) (Prims.op_Subtraction @x0 (BoxInt 1)))))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(222,2-223,27)
             (and
              (implies
               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(223,24-223,25)
               (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x2))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(223,24-223,25)
               (or
                label_4
                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(223,24-223,25)
                (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(222,2-223,27)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 (FStar.IntegerIntervals.under @x1))
                  ;; def=FStar.Math.Lemmas.fsti(185,15-185,16); use=FStar.Matrix.fst(222,2-223,27)
                  (= @x2 @x5))
                 ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(223,14-223,23)
                 (and
                  ;; def=FStar.Math.Lemmas.fsti(185,48-185,53); use=FStar.Matrix.fst(223,14-223,23)
                  (or
                   label_5
                   ;; def=FStar.Math.Lemmas.fsti(185,48-185,53); use=FStar.Matrix.fst(223,14-223,23)
                   (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
                  ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(223,14-223,23)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.unit)
                      ;; def=FStar.Math.Lemmas.fsti(185,64-185,74); use=FStar.Matrix.fst(223,14-223,23)
                      (= (Prims.op_Division @x2 @x1) (BoxInt 0)))
                     ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(223,14-223,23)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(223,14-223,23)
                      (ApplyTT @x3 @x6)))
                    :qid @query.6))))
                :qid @query.5))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Matrix.math_aux_3, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let math_aux_3’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(222,2-223,27)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(220,36-220,37)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(222,2-223,27)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.math_aux_3, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos) (j: FStar.IntegerIntervals.under n).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). j + (m - 1) * n - (m - 1) * n == j ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let math_aux_4’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       (HasType @x2 (FStar.IntegerIntervals.under @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(225,82-225,84)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Matrix.fst(225,47-225,79); use=FStar.Matrix.fst(225,82-225,84)
              (or
               label_2
               ;; def=FStar.Matrix.fst(225,47-225,79); use=FStar.Matrix.fst(225,82-225,84)
               (=
                (Prims.op_Subtraction
                 (Prims.op_Addition @x2 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))
                 (Prims.op_Star (Prims.op_Subtraction @x0 (BoxInt 1)) @x1))
                @x2)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(225,82-225,84)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(225,82-225,84)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(225,82-225,84)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(225,82-225,84)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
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

; QUERY ID: (FStar.Matrix.math_aux_4, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (m: Prims.pos) (n: Prims.pos).
;   (* - Subtyping check failed\n  - Expected type Prims.nat got type Prims.pos *) n > 0 ==> n >= 0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let math_aux_4’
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
       (HasType @x0 Prims.pos)
       (HasType @x1 Prims.pos)
       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(225,82-225,84)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(225,36-225,37)
      (or
       label_1
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(225,82-225,84)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Matrix.math_aux_4, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_fb5904c7fade9e6ff06aa16678e3345c (Universe Term Term) Term)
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
;;; Fact-ids: Name FStar.Seq.Properties.lseq; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(23,4-23,38); use=FStar.Seq.Properties.fsti(23,4-23,38)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_fb5904c7fade9e6ff06aa16678e3345c))
  :named refinement_kinding_Tm_refine_fb5904c7fade9e6ff06aa16678e3345c))
(push) ;; push{1
; universe local constant
(declare-fun uu___222 () Universe)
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
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=Prims.fst(642,11-645,23)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=Prims.fst(642,18-645,23)
      (or
       ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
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



(declare-fun Tm_refine_6d11417cef1762d3eba1b9787c2978cc (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,50-228,86); use=FStar.Matrix.fst(228,50-228,86)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
  :named refinement_kinding_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,50-228,86); use=FStar.Matrix.fst(228,50-228,86)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.Matrix.fst(228,50-228,86)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(228,50-228,55)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.Matrix.fst(228,56-228,86); use=FStar.Matrix.fst(228,50-228,55)
           (= (FStar.Seq.Base.index @u2 @x3 @x4 @x5) (FStar.Seq.Base.index @u2 @x3 @x6 @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.Matrix.fst(228,50-228,86)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.Matrix.fst(228,50-228,86)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_6d11417cef1762d3eba1b9787c2978cc.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
  :named refinement_interpretation_Tm_refine_6d11417cef1762d3eba1b9787c2978cc))
; haseq for Tm_refine_6d11417cef1762d3eba1b9787c2978cc
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,50-228,86); use=FStar.Matrix.fst(228,50-228,86)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_6d11417cef1762d3eba1b9787c2978cc))
  :named haseqTm_refine_6d11417cef1762d3eba1b9787c2978cc))
; i: under n -> Lemma (ensures SB.index p i == SB.index q i)
(declare-fun Tm_arrow_f752d866506105048b8610572c8322e7 (Term Universe Term Term Term) Term)
; kinding_Tm_arrow_f752d866506105048b8610572c8322e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,38-228,86); use=FStar.Matrix.fst(228,38-228,86)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_f752d866506105048b8610572c8322e7 @x0 @u1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_f752d866506105048b8610572c8322e7 @x0 @u1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f752d866506105048b8610572c8322e7))
  :named kinding_Tm_arrow_f752d866506105048b8610572c8322e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,38-228,86); use=FStar.Matrix.fst(228,38-228,86)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f752d866506105048b8610572c8322e7 @x2 @u3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f752d866506105048b8610572c8322e7 @x2 @u3 @x4 @x5 @x6)))
    :qid FStar.Matrix_pre_typing_Tm_arrow_f752d866506105048b8610572c8322e7))
  :named FStar.Matrix_pre_typing_Tm_arrow_f752d866506105048b8610572c8322e7))
; interpretation_Tm_arrow_f752d866506105048b8610572c8322e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,38-228,86); use=FStar.Matrix.fst(228,38-228,86)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f752d866506105048b8610572c8322e7 @x1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Matrix.fst(228,38-228,86); use=FStar.Matrix.fst(228,38-228,86)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.IntegerIntervals.under @x1))
         (HasType (ApplyTT @x0 @x6) (Tm_refine_6d11417cef1762d3eba1b9787c2978cc @u2 @x3 @x4 @x6 @x5)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Matrix_interpretation_Tm_arrow_f752d866506105048b8610572c8322e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f752d866506105048b8610572c8322e7 @x1 @u2 @x3 @x4 @x5)))
    :qid FStar.Matrix_interpretation_Tm_arrow_f752d866506105048b8610572c8322e7))
  :named FStar.Matrix_interpretation_Tm_arrow_f752d866506105048b8610572c8322e7))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(229,4-229,18); use=FStar.Matrix.fst(230,2-231,22)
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













(declare-fun Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(227,45-227,69); use=FStar.Matrix.fst(230,2-231,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_95f2c833df1f413fa27e9de4a44b4e08))
  :named refinement_kinding_Tm_refine_95f2c833df1f413fa27e9de4a44b4e08))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(227,45-227,69); use=FStar.Matrix.fst(230,2-231,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
      (or
       ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
       (= (FStar.Seq.Base.length @u2 @x3 @x1) @x4)
       ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
       (= (FStar.Seq.Base.length @u2 @x3 @x1) @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_95f2c833df1f413fa27e9de4a44b4e08))
  :named refinement_interpretation_Tm_refine_95f2c833df1f413fa27e9de4a44b4e08))
; haseq for Tm_refine_95f2c833df1f413fa27e9de4a44b4e08
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(227,45-227,69); use=FStar.Matrix.fst(230,2-231,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 @u0 @x1 @x2))))
    :qid haseqTm_refine_95f2c833df1f413fa27e9de4a44b4e08))
  :named haseqTm_refine_95f2c833df1f413fa27e9de4a44b4e08))
; _: under n -> prop
(declare-fun Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 (Term) Term)
; kinding_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,38-228,45); use=FStar.Matrix.fst(230,2-231,22)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
  :named kinding_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,38-228,45); use=FStar.Matrix.fst(230,2-231,22)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x2)))
    :qid FStar.Matrix_pre_typing_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
  :named FStar.Matrix_pre_typing_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
; interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,38-228,45); use=FStar.Matrix.fst(230,2-231,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x1))
     (and
      ;; def=FStar.Matrix.fst(228,38-228,45); use=FStar.Matrix.fst(230,2-231,22)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.IntegerIntervals.under @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Matrix_interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x1)))
    :qid FStar.Matrix_interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))
  :named FStar.Matrix_interpretation_Tm_arrow_5b090ffe7d5832e96d8d164bffd88992))

(declare-fun Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 (Term Universe Term Term Term) Term)
; typing_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,56-228,86); use=FStar.Matrix.fst(230,25-230,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x0))
    :pattern ((Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
  :named typing_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
; interpretation_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,56-228,86); use=FStar.Matrix.fst(230,25-230,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      @x3
      (FStar.Seq.Base.index @u2 @x3 @x4 @x0)
      (FStar.Seq.Base.index @u2 @x3 @x5 @x0)))
    :pattern ((ApplyTT (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
  :named interpretation_Tm_abs_047280e73fe8b34af82dbb1fb70e96f7))
; Encoding query formula : forall (c: Type)
;   (n: Prims.pos)
;   (p: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z = n})
;   (q: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z = n})
;   (proof:
;   (i: FStar.IntegerIntervals.under n
;       -> FStar.Pervasives.Lemma (ensures FStar.Seq.Base.index p i == FStar.Seq.Base.index q i))).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       (forall (z: FStar.Seq.Base.seq c).
;           (FStar.Seq.Base.length z >= 0 ==>
;             FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;           (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;               return_val == FStar.Seq.Base.length z ==> n > 0 ==> n >= 0 \/ n > 0) /\
;           (~(FStar.Seq.Base.length z = n) ==>
;             (FStar.Seq.Base.length z >= 0 ==>
;               FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;             (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;                 return_val == FStar.Seq.Base.length z ==> n > 0 ==> n >= 0 \/ n > 0))) /\
;       (forall (any_result: Type).
;           z:
;           FStar.Seq.Base.seq c {FStar.Seq.Base.length z = n \/ FStar.Seq.Base.length z = n} ==
;           any_result ==>
;           (FStar.Seq.Base.length p = n ==>
;             FStar.Seq.Base.length p = n \/ FStar.Seq.Base.length p = n) /\
;           (forall (any_result: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z = n}).
;               p == any_result ==>
;               FStar.Seq.Base.length q = n ==>
;               FStar.Seq.Base.length q = n \/ FStar.Seq.Base.length q = n))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit). p == q ==> p pure_result) ==>
;       (n > 0 ==> n >= 0) /\
;       (forall (any_result: Prims.pos).
;           n == any_result ==>
;           (forall (any_result: FStar.IntegerIntervals.interval_type 0 n).
;               FStar.IntegerIntervals.under n == any_result ==>
;               (forall (return_val: FStar.IntegerIntervals.interval_type 0 n).
;                   return_val == FStar.IntegerIntervals.under n ==>
;                   FStar.IntegerIntervals.under n == return_val ==>
;                   (n > 0 ==> n >= 0) /\
;                   (forall (i: FStar.IntegerIntervals.under n).
;                       (* - Could not prove post-condition *)
;                       (FStar.IntegerIntervals.interval_condition 0 n i ==>
;                         i >= 0 /\ i < FStar.Seq.Base.length p) /\
;                       (forall (any_result: FStar.IntegerIntervals.under n).
;                           i == any_result ==>
;                           (forall (any_result: c).
;                               FStar.Seq.Base.index p i == any_result ==>
;                               FStar.IntegerIntervals.interval_condition 0 n i ==>
;                               i >= 0 /\ i < FStar.Seq.Base.length q))) /\
;                   (forall (any_result: (_: FStar.IntegerIntervals.under n -> Prims.prop)).
;                       (fun i -> FStar.Seq.Base.index p i == FStar.Seq.Base.index q i) == any_result ==>
;                       (forall (pure_result: Prims.unit).
;                           (forall (x: FStar.IntegerIntervals.under n).
;                               FStar.Seq.Base.index p x == FStar.Seq.Base.index q x) ==>
;                           FStar.Seq.Base.equal p q /\
;                           (forall (pure_result: Prims.unit). p == q ==> p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let seq_eq_from_member_eq’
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
       (HasType @x0 (Tm_type uu___222))
       (HasType @x1 Prims.pos)
       (HasType @x2 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___222 @x0 @x1))
       (HasType @x3 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___222 @x0 @x1))
       (HasType @x4 (Tm_arrow_f752d866506105048b8610572c8322e7 @x1 uu___222 @x0 @x2 @x3)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Matrix.fst(230,2-231,22); use=FStar.Matrix.fst(230,2-231,22)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
          (and
           ;; def=FStar.Matrix.fst(229,10-229,18); use=FStar.Matrix.fst(230,2-231,22)
           (forall ((@x6 Term))
            (! (implies
              (HasType @x6 (FStar.Seq.Base.seq uu___222 @x0))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
              (and
               (implies
                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                (>=
                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x6))
                 (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(229,11-229,12)
                (or
                 label_1
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                 (>=
                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x6))
                  (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                 (>
                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x6))
                  (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(230,2-231,22)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(230,2-231,22)
                   (= @x7 (FStar.Seq.Base.length uu___222 @x0 @x6))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(227,68-227,69)
                  (or
                   label_2
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                   (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.3))
               (implies
                ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                (not
                 ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                 (= (FStar.Seq.Base.length uu___222 @x0 @x6) @x1))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
                (and
                 (implies
                  ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                  (>=
                   (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x6))
                   (BoxInt_proj_0 (BoxInt 0)))
                  ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(229,16-229,17)
                  (or
                   label_3
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                   (>=
                    (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x6))
                    (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                   (>
                    (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x6))
                    (BoxInt_proj_0 (BoxInt 0)))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(230,2-231,22)
                 (forall ((@x7 Term))
                  (! (implies
                    (and
                     (HasType @x7 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(230,2-231,22)
                     (= @x7 (FStar.Seq.Base.length uu___222 @x0 @x6))
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                     (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(227,68-227,69)
                    (or
                     label_4
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                     (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                     ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                     (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                   :qid @query.4))))))
             :qid @query.2))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,2-231,22)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (Tm_type uu___222))
               ;; def=Prims.fst(160,31-160,32); use=FStar.Matrix.fst(230,2-231,22)
               (= (Tm_refine_95f2c833df1f413fa27e9de4a44b4e08 uu___222 @x0 @x1) @x6))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
              (and
               (implies
                ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                (= (FStar.Seq.Base.length uu___222 @x0 @x2) @x1)
                ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(229,11-229,12)
                (or
                 label_5
                 ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                 (= (FStar.Seq.Base.length uu___222 @x0 @x2) @x1)
                 ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                 (= (FStar.Seq.Base.length uu___222 @x0 @x2) @x1)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,2-231,22)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___222 @x0 @x1))
                   ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fst(230,2-231,22)
                   (= @x2 @x7)
                   ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                   (= (FStar.Seq.Base.length uu___222 @x0 @x3) @x1))
                  ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(229,16-229,17)
                  (or
                   label_6
                   ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                   (= (FStar.Seq.Base.length uu___222 @x0 @x3) @x1)
                   ;; def=FStar.Matrix.fst(227,56-227,69); use=FStar.Matrix.fst(230,2-231,22)
                   (= (FStar.Seq.Base.length uu___222 @x0 @x3) @x1)))
                 :qid @query.6))))
             :qid @query.5))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(230,2-231,22)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_7 (HasType @x6 Prims.unit))
               ;; def=FStar.Matrix.fst(229,10-229,18); use=FStar.Matrix.fst(230,2-231,22)
               (or
                label_8
                ;; def=FStar.Matrix.fst(229,10-229,18); use=FStar.Matrix.fst(230,2-231,22)
                (= @x2 @x3)))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(230,2-231,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(230,2-231,22)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(230,2-231,22)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(230,2-231,22)
                (ApplyTT @x5 @x6)))
             :qid @query.8)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
          (and
           (implies
            ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
            (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(228,44-228,45)
            (or
             label_9
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,2-231,22)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Prims.pos)
               ;; def=FStar.IntegerIntervals.fst(47,12-47,13); use=FStar.Matrix.fst(230,2-231,22)
               (= @x1 @x6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,2-231,22)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
                  ;; def=FStar.IntegerIntervals.fst(38,27-38,44); use=FStar.Matrix.fst(230,25-230,30)
                  (= (FStar.IntegerIntervals.under @x1) @x7))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(230,2-231,22)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType @x8 (FStar.IntegerIntervals.interval_type (BoxInt 0) @x1))
                     ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(230,2-231,22)
                     (= @x8 (FStar.IntegerIntervals.under @x1))
                     ;; def=FStar.Classical.fsti(196,19-196,20); use=FStar.Matrix.fst(230,2-231,22)
                     (= (FStar.IntegerIntervals.under @x1) @x8))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
                    (and
                     (implies
                      ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,25-230,30)
                      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(228,44-228,45)
                      (or
                       label_10
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,25-230,30)
                       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=FStar.Matrix.fst(230,2-231,22); use=FStar.Matrix.fst(230,2-231,22)
                     (forall ((@x9 Term))
                      (! (implies
                        (HasType @x9 (FStar.IntegerIntervals.under @x1))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,25-230,30)
                        (and
                         (implies
                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(230,25-230,30)
                          (BoxBool_proj_0
                           (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x9))
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,25-230,30)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(228,68-228,69)
                           (or
                            label_11
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,25-230,30)
                            (>= (BoxInt_proj_0 @x9) (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(228,68-228,69)
                           (or
                            label_12
                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,25-230,30)
                            (<
                             (BoxInt_proj_0 @x9)
                             (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x2))))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,25-230,30)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 (FStar.IntegerIntervals.under @x1))
                             ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Matrix.fst(230,25-230,30)
                             (= @x9 @x10))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,25-230,30)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 @x0)
                                ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fst(230,25-230,30)
                                (= (FStar.Seq.Base.index uu___222 @x0 @x2 @x9) @x11)
                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(230,25-230,30)
                                (BoxBool_proj_0
                                 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x9)))
                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,25-230,30)
                               (and
                                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(228,84-228,85)
                                (or
                                 label_13
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,25-230,30)
                                 (>= (BoxInt_proj_0 @x9) (BoxInt_proj_0 (BoxInt 0))))
                                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(228,84-228,85)
                                (or
                                 label_14
                                 ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,25-230,30)
                                 (<
                                  (BoxInt_proj_0 @x9)
                                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x3))))))
                              :qid @query.14)))
                           :qid @query.13))))
                       :qid @query.12))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,2-231,22)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 (Tm_arrow_5b090ffe7d5832e96d8d164bffd88992 @x1))
                         ;; def=FStar.Classical.fsti(196,30-196,31); use=FStar.Matrix.fst(230,2-231,22)
                         (= (Tm_abs_047280e73fe8b34af82dbb1fb70e96f7 @x1 uu___222 @x0 @x2 @x3) @x9))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(230,12-230,24)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.unit)
                            ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.Matrix.fst(230,12-230,24)
                            (forall ((@x11 Term))
                             (! (implies
                               (HasType @x11 (FStar.IntegerIntervals.under @x1))
                               ;; def=FStar.Matrix.fst(228,56-228,86); use=FStar.Matrix.fst(230,12-230,24)
                               (=
                                (FStar.Seq.Base.index uu___222 @x0 @x2 @x11)
                                (FStar.Seq.Base.index uu___222 @x0 @x3 @x11)))
                              :qid @query.17)))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.Matrix.fst(231,5-231,18)
                           (and
                            ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(231,5-231,18)
                            (or
                             label_15
                             ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(231,5-231,18)
                             (Valid
                              ;; def=FStar.Seq.Base.fsti(188,15-188,28); use=FStar.Matrix.fst(231,5-231,18)
                              (FStar.Seq.Base.equal uu___222 @x0 @x2 @x3)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(231,5-231,18)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 Prims.unit)
                                ;; def=FStar.Seq.Base.fsti(189,14-189,22); use=FStar.Matrix.fst(231,5-231,18)
                                (= @x2 @x3))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(231,5-231,18)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(231,5-231,18)
                                (ApplyTT @x5 @x11)))
                              :qid @query.18))))
                          :qid @query.16)))
                       :qid @query.15))))
                   :qid @query.11)))
                :qid @query.10)))
             :qid @query.9))))
         :qid @query.7))))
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

; QUERY ID: (FStar.Matrix.seq_eq_from_member_eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___222 () Universe)
(declare-fun label_9 () Bool)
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
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.Matrix.fst(230,2-231,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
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





(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Matrix.fst(228,50-228,86); use=FStar.Matrix.fst(230,2-231,22)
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
; Encoding query formula : forall (c: Type) (n: Prims.pos).
;   (forall (z: FStar.Seq.Base.seq c).
;       (FStar.Seq.Base.length z >= 0 ==> FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;       (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;           return_val == FStar.Seq.Base.length z ==> n > 0 ==> n >= 0 \/ n > 0)) /\
;   (forall (p: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z = n}).
;       (forall (z: FStar.Seq.Base.seq c).
;           (FStar.Seq.Base.length z >= 0 ==>
;             FStar.Seq.Base.length z >= 0 \/ FStar.Seq.Base.length z > 0) /\
;           (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;               return_val == FStar.Seq.Base.length z ==> n > 0 ==> n >= 0 \/ n > 0)) /\
;       (forall (q: z: FStar.Seq.Base.seq c {FStar.Seq.Base.length z = n}).
;           (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;           (n > 0 ==> n >= 0) /\
;           (forall (i: FStar.IntegerIntervals.under n) (_: Prims.squash Prims.l_True).
;               (* - Could not prove post-condition *)
;               (FStar.IntegerIntervals.interval_condition 0 n i ==>
;                 i >= 0 /\ i < FStar.Seq.Base.length p) /\
;               (forall (any_result: FStar.IntegerIntervals.under n).
;                   i == any_result ==>
;                   (forall (any_result: c).
;                       FStar.Seq.Base.index p i == any_result ==>
;                       FStar.IntegerIntervals.interval_condition 0 n i ==>
;                       i >= 0 /\ i < FStar.Seq.Base.length q)))))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let seq_eq_from_member_eq’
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
      (and (HasType @x0 (Tm_type uu___222)) (HasType @x1 Prims.pos))
      (and
       ;; def=FStar.Matrix.fst(230,2-231,22); use=FStar.Matrix.fst(230,2-231,22)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (FStar.Seq.Base.seq uu___222 @x0))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
          (and
           (implies
            ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
            (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(227,56-227,67)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
             (>= (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
             (> (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x2)) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(230,2-231,22)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(230,2-231,22)
               (= @x3 (FStar.Seq.Base.length uu___222 @x0 @x2))
               ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
               (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(227,68-227,69)
              (or
               label_2
               ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
               (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
               (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
         :qid @query.1))
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___222 @x0 @x1))
          (and
           ;; def=FStar.Matrix.fst(230,2-231,22); use=FStar.Matrix.fst(230,2-231,22)
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (FStar.Seq.Base.seq uu___222 @x0))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
              (and
               (implies
                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                (>=
                 (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x3))
                 (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(227,56-227,67)
                (or
                 label_3
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                 (>=
                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x3))
                  (BoxInt_proj_0 (BoxInt 0)))
                 ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                 (>
                  (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x3))
                  (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Matrix.fst(230,2-231,22)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Matrix.fst(230,2-231,22)
                   (= @x4 (FStar.Seq.Base.length uu___222 @x0 @x3))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(642,18-645,23); use=FStar.Matrix.fst(227,68-227,69)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                   (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                 :qid @query.5))))
             :qid @query.4))
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (Tm_refine_fb5904c7fade9e6ff06aa16678e3345c uu___222 @x0 @x1))
              ;; def=FStar.Matrix.fst(230,2-231,22); use=FStar.Matrix.fst(230,2-231,22)
              (and
               (implies
                ;; def=Prims.fst(645,18-645,23); use=FStar.Matrix.fst(230,2-231,22)
                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(228,44-228,45)
                (or
                 label_5
                 ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                 (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=FStar.Matrix.fst(230,2-231,22); use=FStar.Matrix.fst(230,2-231,22)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x4 (FStar.IntegerIntervals.under @x1))
                   (HasType @x5 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Matrix.fst(230,2-231,22)
                  (and
                   (implies
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(230,2-231,22)
                    (BoxBool_proj_0 (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x4))
                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,2-231,22)
                    (and
                     ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(228,68-228,69)
                     (or
                      label_6
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                      (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0))))
                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(228,68-228,69)
                     (or
                      label_7
                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,2-231,22)
                      (<
                       (BoxInt_proj_0 @x4)
                       (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x2))))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,2-231,22)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (FStar.IntegerIntervals.under @x1))
                       ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=FStar.Matrix.fst(230,2-231,22)
                       (= @x4 @x6))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Matrix.fst(230,2-231,22)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 @x0)
                          ;; def=Prims.fst(160,41-160,42); use=FStar.Matrix.fst(230,2-231,22)
                          (= (FStar.Seq.Base.index uu___222 @x0 @x2 @x4) @x7)
                          ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Matrix.fst(230,2-231,22)
                          (BoxBool_proj_0
                           (FStar.IntegerIntervals.interval_condition (BoxInt 0) @x1 @x4)))
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,2-231,22)
                         (and
                          ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(228,84-228,85)
                          (or
                           label_8
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Matrix.fst(230,2-231,22)
                           (>= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (BoxInt 0))))
                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(228,84-228,85)
                          (or
                           label_9
                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=FStar.Matrix.fst(230,2-231,22)
                           (<
                            (BoxInt_proj_0 @x4)
                            (BoxInt_proj_0 (FStar.Seq.Base.length uu___222 @x0 @x3))))))
                        :qid @query.9)))
                     :qid @query.8))))
                 :qid @query.7))))
             :qid @query.6))))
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

; QUERY ID: (FStar.Matrix.seq_eq_from_member_eq, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.pos).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     x > 1 /\ (forall (pure_result: Prims.unit). x - 1 > 0 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let math_wut_lemma’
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
      (HasType @x0 Prims.pos)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Matrix.fst(233,46-233,49); use=FStar.Matrix.fst(233,71-233,73)
          (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 1)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Matrix.fst(233,71-233,73)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.Matrix.fst(233,60-233,67); use=FStar.Matrix.fst(233,71-233,73)
              (or
               label_2
               ;; def=FStar.Matrix.fst(233,60-233,67); use=FStar.Matrix.fst(233,71-233,73)
               (> (BoxInt_proj_0 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(233,71-233,73)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(233,71-233,73)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(233,71-233,73)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Matrix.fst(233,71-233,73)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x1 @x2)))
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

; QUERY ID: (FStar.Matrix.math_wut_lemma, 1)
; STATUS: unsat
