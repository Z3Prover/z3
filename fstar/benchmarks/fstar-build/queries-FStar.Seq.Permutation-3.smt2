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
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.index_fun (Universe Term Term) Term)
(declare-fun FStar.Seq.Permutation.is_permutation (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.remove_i (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Permutation.seqperm (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.split (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.un_snoc (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: under (length s) -> under (length s)
(declare-fun Tm_arrow_1ffe7b8a81a94cc137892ec25965664e (Universe Term Term) Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_23fba0a82320a7b298aae408d385807b (Universe Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_5d9696350a157477e21b91be2606dfff (Universe Term) Term)
(declare-fun Tm_refine_7ee80f96cc98cf5de48d568b17fdfc4d (Universe Term Term) Term)
(declare-fun Tm_refine_97ae7a69cd5f02d44d6644f169486ebb (Term Term) Term)
(declare-fun Tm_refine_9a97b1e6b8592dc7d674835070a48bbc (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b372a24d89856fd2323cc7a66e574377 (Universe Term Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 (Term Term) Term)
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
;;; Fact-ids: Name FStar.Algebra.CommMonoid.Equiv.int_plus_cm; Namespace FStar.Algebra.CommMonoid.Equiv
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
; interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fsti(39,29-39,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u1 @x2 @x3))
     (and
      ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fsti(39,29-39,73)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3)))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.IntegerIntervals.under (FStar.Seq.Base.length @u1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u1 @x2 @x3)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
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
; Equation for FStar.Seq.Permutation.index_fun
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,4-39,13); use=FStar.Seq.Permutation.fsti(39,4-39,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Permutation.index_fun @u0 @x1 @x2)
     (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u0 @x1 @x2))
    :pattern ((FStar.Seq.Permutation.index_fun @u0 @x1 @x2))
    :qid equation_FStar.Seq.Permutation.index_fun))
  :named equation_FStar.Seq.Permutation.index_fun))
; Equation for FStar.Seq.Permutation.remove_i
;;; Fact-ids: Name FStar.Seq.Permutation.remove_i; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fst(380,4-380,12); use=FStar.Seq.Permutation.fst(380,4-380,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Permutation.remove_i @u0 @x1 @x2 @x3)
     (let ((@lb4 (FStar.Seq.Properties.split @u0 @x1 @x2 @x3)))
      (FStar.Pervasives.Native.Mktuple2
       @u0
       @u0
       @x1
       (FStar.Seq.Base.seq @u0 @x1)
       (FStar.Seq.Properties.head @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
       (FStar.Seq.Base.append
        @u0
        @x1
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
        (FStar.Seq.Properties.tail @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))))
    :pattern ((FStar.Seq.Permutation.remove_i @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Permutation.remove_i))
  :named equation_FStar.Seq.Permutation.remove_i))
; Equation for FStar.Seq.Permutation.seqperm
;;; Fact-ids: Name FStar.Seq.Permutation.seqperm; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(57,4-57,11); use=FStar.Seq.Permutation.fsti(57,4-57,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Permutation.seqperm @u0 @x1 @x2 @x3)
     (Tm_refine_23fba0a82320a7b298aae408d385807b @u0 @x1 @x2 @x3))
    :pattern ((FStar.Seq.Permutation.seqperm @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Permutation.seqperm))
  :named equation_FStar.Seq.Permutation.seqperm))
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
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
; haseq for Tm_refine_23fba0a82320a7b298aae408d385807b
;;; Fact-ids: Name FStar.Seq.Permutation.seqperm; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(58,2-58,43); use=FStar.Seq.Permutation.fsti(58,2-58,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_23fba0a82320a7b298aae408d385807b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Permutation.index_fun @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_23fba0a82320a7b298aae408d385807b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_23fba0a82320a7b298aae408d385807b))
  :named haseqTm_refine_23fba0a82320a7b298aae408d385807b))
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
; kinding_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,29-39,73); use=FStar.Seq.Permutation.fsti(39,29-39,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_1ffe7b8a81a94cc137892ec25965664e @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
  :named kinding_Tm_arrow_1ffe7b8a81a94cc137892ec25965664e))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name FStar.Seq.Permutation.seqperm; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(58,2-58,43); use=FStar.Seq.Permutation.fsti(58,2-58,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_23fba0a82320a7b298aae408d385807b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Permutation.index_fun @u2 @x3 @x4))
      ;; def=FStar.Seq.Permutation.fsti(58,19-58,41); use=FStar.Seq.Permutation.fsti(58,19-58,41)
      (Valid
       ;; def=FStar.Seq.Permutation.fsti(58,19-58,41); use=FStar.Seq.Permutation.fsti(58,19-58,41)
       (FStar.Seq.Permutation.is_permutation @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_23fba0a82320a7b298aae408d385807b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_23fba0a82320a7b298aae408d385807b))
  :named refinement_interpretation_Tm_refine_23fba0a82320a7b298aae408d385807b))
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
;;; Fact-ids: Name FStar.Seq.Permutation.seqperm; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(58,2-58,43); use=FStar.Seq.Permutation.fsti(58,2-58,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_23fba0a82320a7b298aae408d385807b @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_23fba0a82320a7b298aae408d385807b @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_23fba0a82320a7b298aae408d385807b))
  :named refinement_kinding_Tm_refine_23fba0a82320a7b298aae408d385807b))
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
;;; Fact-ids: Name FStar.IntegerIntervals.interval_type; Namespace FStar.IntegerIntervals
(assert
 (! ;; def=FStar.IntegerIntervals.fst(35,47-35,78); use=FStar.IntegerIntervals.fst(35,47-35,78)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fcf1a3596fffd49dd2e91f2678358f19 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
  :named refinement_kinding_Tm_refine_fcf1a3596fffd49dd2e91f2678358f19))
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
;;; Fact-ids: Name FStar.Seq.Permutation.index_fun; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(39,4-39,13); use=FStar.Seq.Permutation.fsti(39,4-39,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Permutation.index_fun @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Seq.Permutation.index_fun @u0 @x1 @x2))
    :qid typing_FStar.Seq.Permutation.index_fun))
  :named typing_FStar.Seq.Permutation.index_fun))
; free var typing
;;; Fact-ids: Name FStar.Seq.Permutation.is_permutation; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fst(23,4-23,18); use=FStar.Seq.Permutation.fst(23,4-23,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x4 (FStar.Seq.Permutation.index_fun @u0 @x1 @x2)))
     (HasType (FStar.Seq.Permutation.is_permutation @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Seq.Permutation.is_permutation @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Permutation.is_permutation))
  :named typing_FStar.Seq.Permutation.is_permutation))
; free var typing
;;; Fact-ids: Name FStar.Seq.Permutation.remove_i; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fst(380,4-380,12); use=FStar.Seq.Permutation.fst(380,4-380,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2)))
     (HasType
      (FStar.Seq.Permutation.remove_i @u0 @x1 @x2 @x3)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 @x1 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((FStar.Seq.Permutation.remove_i @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Permutation.remove_i))
  :named typing_FStar.Seq.Permutation.remove_i))
; free var typing
;;; Fact-ids: Name FStar.Seq.Permutation.seqperm; Namespace FStar.Seq.Permutation
(assert
 (! ;; def=FStar.Seq.Permutation.fsti(57,4-57,11); use=FStar.Seq.Permutation.fsti(57,4-57,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Permutation.seqperm @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((FStar.Seq.Permutation.seqperm @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Permutation.seqperm))
  :named typing_FStar.Seq.Permutation.seqperm))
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
(declare-fun uu___456 () Universe)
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
(declare-fun Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(388,25-388,78); use=FStar.Seq.Permutation.fst(388,25-388,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9))
  :named refinement_kinding_Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(388,25-388,78); use=FStar.Seq.Permutation.fst(388,25-388,78)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Seq.Permutation.fst(388,26-388,56); use=FStar.Seq.Permutation.fst(388,26-388,56)
      (= (FStar.Seq.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x5))
      ;; def=FStar.Seq.Permutation.fst(388,60-388,77); use=FStar.Seq.Permutation.fst(388,60-388,77)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x4)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9))
  :named refinement_interpretation_Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9))
; haseq for Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(388,25-388,78); use=FStar.Seq.Permutation.fst(388,25-388,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6bb88a3174f0edceefd8b273be4fb9f9))
  :named haseqTm_refine_6bb88a3174f0edceefd8b273be4fb9f9))













; i: nat{i < b} -> j: nat{j < b}
(declare-fun Tm_arrow_303cbbd3e5440402132209adcf558565 (Term) Term)
; kinding_Tm_arrow_303cbbd3e5440402132209adcf558565
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(395,11-396,24); use=FStar.Seq.Permutation.fst(392,4-401,6)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_303cbbd3e5440402132209adcf558565 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_303cbbd3e5440402132209adcf558565 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_303cbbd3e5440402132209adcf558565))
  :named kinding_Tm_arrow_303cbbd3e5440402132209adcf558565))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(395,11-396,24); use=FStar.Seq.Permutation.fst(392,4-401,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_303cbbd3e5440402132209adcf558565 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_303cbbd3e5440402132209adcf558565 @x2)))
    :qid FStar.Seq.Permutation_pre_typing_Tm_arrow_303cbbd3e5440402132209adcf558565))
  :named FStar.Seq.Permutation_pre_typing_Tm_arrow_303cbbd3e5440402132209adcf558565))
; interpretation_Tm_arrow_303cbbd3e5440402132209adcf558565
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(395,11-396,24); use=FStar.Seq.Permutation.fst(392,4-401,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_303cbbd3e5440402132209adcf558565 @x1))
     (and
      ;; def=FStar.Seq.Permutation.fst(395,11-396,24); use=FStar.Seq.Permutation.fst(392,4-401,6)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1))
         (HasType (ApplyTT @x0 @x2) (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x1)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Seq.Permutation_interpretation_Tm_arrow_303cbbd3e5440402132209adcf558565.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_303cbbd3e5440402132209adcf558565 @x1)))
    :qid FStar.Seq.Permutation_interpretation_Tm_arrow_303cbbd3e5440402132209adcf558565))
  :named FStar.Seq.Permutation_interpretation_Tm_arrow_303cbbd3e5440402132209adcf558565))













(declare-fun Tm_abs_90774381be4c887582caa4c0bab5e1c0 (Term Term) Term)
; typing_Tm_abs_90774381be4c887582caa4c0bab5e1c0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_90774381be4c887582caa4c0bab5e1c0 @x0 @x1)
     (Tm_arrow_303cbbd3e5440402132209adcf558565 @x0))
    :pattern ((Tm_abs_90774381be4c887582caa4c0bab5e1c0 @x0 @x1))
    :qid typing_Tm_abs_90774381be4c887582caa4c0bab5e1c0))
  :named typing_Tm_abs_90774381be4c887582caa4c0bab5e1c0))
; interpretation_Tm_abs_90774381be4c887582caa4c0bab5e1c0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_90774381be4c887582caa4c0bab5e1c0 @x1 @x2) @x0)
     (let ((@lb3 (Prims.op_LessThan (ApplyTT @x2 @x0) (ApplyTT @x2 @x1))))
      (ite
       (= @lb3 (BoxBool true))
       (ApplyTT @x2 @x0)
       (Prims.op_Subtraction (ApplyTT @x2 @x0) (BoxInt 1)))))
    :pattern ((ApplyTT (Tm_abs_90774381be4c887582caa4c0bab5e1c0 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_90774381be4c887582caa4c0bab5e1c0))
  :named interpretation_Tm_abs_90774381be4c887582caa4c0bab5e1c0))

; Encoding query formula : forall (a: Type)
;   (s0: FStar.Seq.Base.seq a)
;   (s1: FStar.Seq.Base.seq a)
;   (_:
;   Prims.squash (FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\ FStar.Seq.Base.length s0 > 0
;     ))
;   (p: FStar.Seq.Permutation.seqperm s0 s1).
;   FStar.Seq.Base.length s0 <> 0 /\
;   (forall (any_result: FStar.Seq.Base.seq a).
;       s0 == any_result ==>
;       (forall (any_result:
;           r:
;           (FStar.Seq.Base.seq a & a)
;             { s0 ==
;               FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                 (FStar.Pervasives.Native.snd r) }).
;           FStar.Seq.Properties.un_snoc s0 == any_result ==>
;           (forall (return_val:
;               r:
;               (FStar.Seq.Base.seq a & a)
;                 { s0 ==
;                   FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                     (FStar.Pervasives.Native.snd r) }).
;               return_val == FStar.Seq.Properties.un_snoc s0 ==>
;               FStar.Seq.Properties.un_snoc s0 == return_val ==>
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s0) == any_result ==>
;                   FStar.IntegerIntervals.interval_condition 0
;                     (FStar.Seq.Base.length s0)
;                     (FStar.Seq.Base.length s0 - 1) /\
;                   (forall (return_val: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                       return_val == FStar.Seq.Base.length s0 - 1 ==>
;                       (forall (any_result: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                           p (FStar.Seq.Base.length s0 - 1) == any_result ==>
;                           FStar.IntegerIntervals.interval_condition 0
;                             (FStar.Seq.Base.length s0)
;                             (p (FStar.Seq.Base.length s0 - 1)) ==>
;                           p (FStar.Seq.Base.length s0 - 1) >= 0 /\
;                           p (FStar.Seq.Base.length s0 - 1) < FStar.Seq.Base.length s1)))))) /\
;   (forall (pure_result: Prims.unit).
;       (FStar.Seq.Permutation.is_permutation s0 s1 p <==>
;         FStar.Seq.Base.length s0 == FStar.Seq.Base.length s1 /\
;         (forall (x: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0))
;             (y: FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;             {:pattern p x; p y}
;             x <> y ==> p x <> p y) /\
;         (forall (i: Prims.nat{i < FStar.Seq.Base.length s0}).
;             {:pattern FStar.Seq.Base.index s1 (p i)}
;             FStar.Seq.Base.index s0 i == FStar.Seq.Base.index s1 (p i))) ==>
;       FStar.Seq.Base.length s0 <> 0 /\
;       (forall (any_result: FStar.Seq.Base.seq a).
;           s0 == any_result ==>
;           (forall (any_result:
;               r:
;               (FStar.Seq.Base.seq a & a)
;                 { s0 ==
;                   FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                     (FStar.Pervasives.Native.snd r) }).
;               FStar.Seq.Properties.un_snoc s0 == any_result ==>
;               FStar.Seq.Base.length s0 <> 0 /\
;               (forall (any_result: FStar.Seq.Base.seq a).
;                   s0 == any_result ==>
;                   (forall (any_result:
;                       r:
;                       (FStar.Seq.Base.seq a & a)
;                         { s0 ==
;                           FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                             (FStar.Pervasives.Native.snd r) }).
;                       FStar.Seq.Properties.un_snoc s0 == any_result ==>
;                       (forall (return_val:
;                           r:
;                           (FStar.Seq.Base.seq a & a)
;                             { s0 ==
;                               FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst r)
;                                 (FStar.Pervasives.Native.snd r) }).
;                           return_val == FStar.Seq.Properties.un_snoc s0 ==>
;                           FStar.Seq.Properties.un_snoc s0 == return_val ==>
;                           (forall (any_result: FStar.Seq.Base.seq a).
;                               FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc s0) ==
;                               any_result ==>
;                               FStar.IntegerIntervals.interval_condition 0
;                                 (FStar.Seq.Base.length s0)
;                                 (FStar.Seq.Base.length s0 - 1) /\
;                               (forall (return_val:
;                                   FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                                   return_val == FStar.Seq.Base.length s0 - 1 ==>
;                                   (forall (any_result:
;                                       FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                                       p (FStar.Seq.Base.length s0 - 1) == any_result ==>
;                                       FStar.IntegerIntervals.interval_condition 0
;                                         (FStar.Seq.Base.length s0)
;                                         (p (FStar.Seq.Base.length s0 - 1)) ==>
;                                       p (FStar.Seq.Base.length s0 - 1) >= 0 /\
;                                       p (FStar.Seq.Base.length s0 - 1) < FStar.Seq.Base.length s1)))
;                       ))) /\
;               (forall (b: FStar.Seq.Base.seq a) (b: a).
;                   any_result == (b, b) ==>
;                   (forall (b: Prims.nat).
;                       FStar.Seq.Base.length b == b ==>
;                       (forall (i: Prims.nat{i < b}).
;                           (* - Could not prove post-condition *)
;                           (i >= 0 /\ i < b ==>
;                             FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) i
;                           ) /\
;                           (forall (any_result: i: Prims.nat{i < b}).
;                               i == any_result ==>
;                               (forall (any_result:
;                                   FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                                   p i == any_result ==>
;                                   (forall (return_val:
;                                       FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                                       return_val == p i ==>
;                                       p i == return_val ==>
;                                       (b >= 0 ==>
;                                         FStar.IntegerIntervals.interval_condition 0
;                                           (FStar.Seq.Base.length s0)
;                                           b) /\
;                                       (forall (any_result: Prims.nat).
;                                           b == any_result ==>
;                                           (forall (any_result:
;                                               FStar.IntegerIntervals.under (FStar.Seq.Base.length s0
;                                                 )).
;                                               p b == any_result ==>
;                                               (forall (return_val:
;                                                   FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                                         s0)).
;                                                   return_val == p b ==>
;                                                   p b == return_val ==>
;                                                   (forall (any_result: Prims.bool).
;                                                       p i < p b == any_result ==>
;                                                       (forall (k:
;                                                           Prims.pure_post (j: Prims.nat{j < b})).
;                                                           (forall (x: j: Prims.nat{j < b}).
;                                                               {:pattern Prims.guard_free (k x)}
;                                                               k x) ==>
;                                                           (p i < p b == true ==>
;                                                             (i >= 0 /\ i < b ==>
;                                                               FStar.IntegerIntervals.interval_condition
;                                                                 0
;                                                                 (FStar.Seq.Base.length s0)
;                                                                 i) /\
;                                                             (forall (any_result:
;                                                                 i: Prims.nat{i < b}).
;                                                                 i == any_result ==>
;                                                                 (forall (any_result:
;                                                                     FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                                                           s0)).
;                                                                     p i == any_result ==>
;                                                                     FStar.IntegerIntervals.interval_condition
;                                                                       0
;                                                                       (FStar.Seq.Base.length s0)
;                                                                       (p i) ==>
;                                                                     p i >= 0 /\ p i < b))) /\
;                                                           (~(p i < p b = true) ==>
;                                                             (forall (b: Prims.bool).
;                                                                 p i < p b == b ==>
;                                                                 (i >= 0 /\ i < b ==>
;                                                                   FStar.IntegerIntervals.interval_condition
;                                                                     0
;                                                                     (FStar.Seq.Base.length s0)
;                                                                     i) /\
;                                                                 (forall (any_result:
;                                                                     i: Prims.nat{i < b}).
;                                                                     i == any_result ==>
;                                                                     (forall (any_result:
;                                                                         FStar.IntegerIntervals.under
;                                                                           (FStar.Seq.Base.length s0))
;                                                                       .
;                                                                         p i == any_result ==>
;                                                                         (forall (return_val:
;                                                                             FStar.IntegerIntervals.under
;                                                                               (FStar.Seq.Base.length
;                                                                                   s0)).
;                                                                             return_val == p i ==>
;                                                                             p i == return_val ==>
;                                                                             (forall (any_result:
;                                                                                 Prims.int).
;                                                                                 p i - 1 ==
;                                                                                 any_result ==>
;                                                                                 p i - 1 >= 0 /\
;                                                                                 p i - 1 < b)))))))))
;                                           )))))) /\
;                       (forall (any_result: (i: Prims.nat{i < b} -> j: Prims.nat{j < b})).
;                           (fun i ->
;                               (match p i < p b with
;                                 | true -> p i
;                                 | _ -> p i - 1)
;                               <:
;                               j: Prims.nat{j < b}) ==
;                           any_result ==>
;                           (b >= 0 ==>
;                             FStar.IntegerIntervals.interval_condition 0 (FStar.Seq.Base.length s0) b
;                           ) /\
;                           (forall (any_result: Prims.nat).
;                               b == any_result ==>
;                               (forall (any_result:
;                                   FStar.IntegerIntervals.under (FStar.Seq.Base.length s0)).
;                                   p b == any_result ==>
;                                   (FStar.IntegerIntervals.interval_condition 0
;                                       (FStar.Seq.Base.length s0)
;                                       (p b) ==>
;                                     p b >= 0 /\ p b < FStar.Seq.Base.length s1) /\
;                                   (forall (return_val: i: Prims.nat{i < FStar.Seq.Base.length s1}).
;                                       return_val == p b ==>
;                                       p b == return_val ==>
;                                       (forall (any_result: a & FStar.Seq.Base.seq a).
;                                           FStar.Seq.Permutation.remove_i s1 (p b) == any_result ==>
;                                           FStar.Seq.Base.length s0 <> 0 /\
;                                           (forall (any_result: FStar.Seq.Base.seq a).
;                                               s0 == any_result ==>
;                                               (forall (any_result:
;                                                   r:
;                                                   (FStar.Seq.Base.seq a & a)
;                                                     { s0 ==
;                                                       FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst
;                                                             r)
;                                                         (FStar.Pervasives.Native.snd r) }).
;                                                   FStar.Seq.Properties.un_snoc s0 == any_result ==>
;                                                   (forall (return_val:
;                                                       r:
;                                                       (FStar.Seq.Base.seq a & a)
;                                                         { s0 ==
;                                                           FStar.Seq.Properties.snoc (FStar.Pervasives.Native.fst
;                                                                 r)
;                                                             (FStar.Pervasives.Native.snd r) }).
;                                                       return_val == FStar.Seq.Properties.un_snoc s0 ==>
;                                                       FStar.Seq.Properties.un_snoc s0 == return_val ==>
;                                                       (forall (any_result: FStar.Seq.Base.seq a).
;                                                           FStar.Pervasives.Native.fst (FStar.Seq.Properties.un_snoc
;                                                                 s0) ==
;                                                           any_result ==>
;                                                           FStar.IntegerIntervals.interval_condition 0
;                                                             (FStar.Seq.Base.length s0)
;                                                             (FStar.Seq.Base.length s0 - 1) /\
;                                                           (forall (return_val:
;                                                               FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                                                     s0)).
;                                                               return_val ==
;                                                               FStar.Seq.Base.length s0 - 1 ==>
;                                                               (forall (any_result:
;                                                                   FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                                                         s0)).
;                                                                   p (FStar.Seq.Base.length s0 - 1) ==
;                                                                   any_result ==>
;                                                                   FStar.IntegerIntervals.interval_condition
;                                                                     0
;                                                                     (FStar.Seq.Base.length s0)
;                                                                     (p (FStar.Seq.Base.length s0 - 1
;                                                                         )) ==>
;                                                                   p (FStar.Seq.Base.length s0 - 1) >=
;                                                                   0 /\
;                                                                   p (FStar.Seq.Base.length s0 - 1) <
;                                                                   FStar.Seq.Base.length s1)))))) /\
;                                           (forall (b: a) (b: FStar.Seq.Base.seq a).
;                                               any_result == (b, b) ==>
;                                               (forall (t: Prims.int).
;                                                   FStar.IntegerIntervals.interval_condition 0
;                                                     (FStar.Seq.Base.length b)
;                                                     t ==>
;                                                   t >= 0 /\ t < b) /\
;                                               (forall (i: Prims.nat{i < b}) (i: Prims.int).
;                                                   i >= 0 /\ i < b ==>
;                                                   FStar.IntegerIntervals.interval_condition 0
;                                                     (FStar.Seq.Base.length b)
;                                                     i) /\
;                                               (forall (any_result:
;                                                   (i: Prims.nat{i < b} -> j: Prims.nat{j < b})).
;                                                   any_result == any_result ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       (FStar.Seq.Permutation.is_permutation b
;                                                           b
;                                                           any_result <==>
;                                                         FStar.Seq.Base.length b ==
;                                                         FStar.Seq.Base.length b /\
;                                                         (forall (x:
;                                                             FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                                                   b))
;                                                             (y:
;                                                             FStar.IntegerIntervals.under (FStar.Seq.Base.length
;                                                                   b)).
;                                                             x <> y ==> any_result x <> any_result y) /\
;                                                         (forall (i:
;                                                             Prims.nat{i < FStar.Seq.Base.length b}).
;                                                             FStar.Seq.Base.index b i ==
;                                                             FStar.Seq.Base.index b (any_result i))) ==>
;                                                       (forall (t: Prims.int).
;                                                           FStar.IntegerIntervals.interval_condition 0
;                                                             (FStar.Seq.Base.length (FStar.Pervasives.Native.fst
;                                                                     (FStar.Seq.Properties.un_snoc s0
;                                                                     )))
;                                                             t ==>
;                                                           t >= 0 /\ t < b) /\
;                                                       (forall (i: Prims.nat{i < b}) (i: Prims.int).
;                                                           i >= 0 /\ i < b ==>
;                                                           FStar.IntegerIntervals.interval_condition 0
;                                                             (FStar.Seq.Base.length (FStar.Pervasives.Native.fst
;                                                                     (FStar.Seq.Properties.un_snoc s0
;                                                                     )))
;                                                             i) /\
;                                                       FStar.Seq.Permutation.is_permutation (FStar.Pervasives.Native.fst
;                                                             (FStar.Seq.Properties.un_snoc s0))
;                                                         (FStar.Pervasives.Native.snd (FStar.Seq.Permutation.remove_i
;                                                                 s1
;                                                                 (p (FStar.Seq.Base.length s0 - 1))))
;                                                         any_result)))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_perm'’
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
       (HasType @x0 (Tm_type uu___456))
       (HasType @x1 (FStar.Seq.Base.seq uu___456 @x0))
       (HasType @x2 (FStar.Seq.Base.seq uu___456 @x0))
       (HasType @x3 (Tm_refine_6bb88a3174f0edceefd8b273be4fb9f9 uu___456 @x0 @x1 @x2))
       (HasType @x4 (FStar.Seq.Permutation.seqperm uu___456 @x0 @x1 @x2)))
      ;; def=Prims.fst(409,36-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
      (and
       ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(390,35-390,37)
       (or
        label_1
        ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(392,4-401,6)
        (not (= (FStar.Seq.Base.length uu___456 @x0 @x1) (BoxInt 0))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (FStar.Seq.Base.seq uu___456 @x0))
           ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Permutation.fst(392,4-401,6)
           (= @x1 @x5))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___456 @x1 @x0))
              ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(392,4-401,6)
              (= (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1) @x6))
             ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(392,4-401,6)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___456 @x1 @x0))
                 ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(392,4-401,6)
                 (= @x7 (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1))
                 ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Permutation.fst(392,4-401,6)
                 (= (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1) @x7))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 (FStar.Seq.Base.seq uu___456 @x0))
                    ;; def=FStar.Seq.Permutation.fsti(57,23-57,25); use=FStar.Seq.Permutation.fst(392,4-401,6)
                    (=
                     (FStar.Pervasives.Native.fst
                      uu___456
                      uu___456
                      (FStar.Seq.Base.seq uu___456 @x0)
                      @x0
                      (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1))
                     @x8))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
                   (and
                    ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(391,38-391,57)
                    (or
                     label_2
                     ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(392,4-401,6)
                     (BoxBool_proj_0
                      (FStar.IntegerIntervals.interval_condition
                       (BoxInt 0)
                       (FStar.Seq.Base.length uu___456 @x0 @x1)
                       (Prims.op_Subtraction (FStar.Seq.Base.length uu___456 @x0 @x1) (BoxInt 1)))))
                    ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(392,4-401,6)
                    (forall ((@x9 Term))
                     (! (implies
                       (and
                        (HasType
                         @x9
                         (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___456 @x0 @x1)))
                        ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(392,4-401,6)
                        (=
                         @x9
                         (Prims.op_Subtraction (FStar.Seq.Base.length uu___456 @x0 @x1) (BoxInt 1))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
                       (forall ((@x10 Term))
                        (! (implies
                          (and
                           (HasType
                            @x10
                            (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___456 @x0 @x1)))
                           ;; def=FStar.Seq.Permutation.fst(380,26-391,58); use=FStar.Seq.Permutation.fst(392,4-401,6)
                           (=
                            (ApplyTT
                             @x4
                             (Prims.op_Subtraction
                              (FStar.Seq.Base.length uu___456 @x0 @x1)
                              (BoxInt 1)))
                            @x10)
                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(392,4-401,6)
                           (BoxBool_proj_0
                            (FStar.IntegerIntervals.interval_condition
                             (BoxInt 0)
                             (FStar.Seq.Base.length uu___456 @x0 @x1)
                             (ApplyTT
                              @x4
                              (Prims.op_Subtraction
                               (FStar.Seq.Base.length uu___456 @x0 @x1)
                               (BoxInt 1))))))
                          ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(392,4-401,6)
                          (and
                           ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(391,35-391,58)
                           (or
                            label_3
                            ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(392,4-401,6)
                            (>=
                             (BoxInt_proj_0
                              (ApplyTT
                               @x4
                               (Prims.op_Subtraction
                                (FStar.Seq.Base.length uu___456 @x0 @x1)
                                (BoxInt 1))))
                             (BoxInt_proj_0 (BoxInt 0))))
                           ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(391,35-391,58)
                           (or
                            label_4
                            ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(392,4-401,6)
                            (<
                             (BoxInt_proj_0
                              (ApplyTT
                               @x4
                               (Prims.op_Subtraction
                                (FStar.Seq.Base.length uu___456 @x0 @x1)
                                (BoxInt 1))))
                             (BoxInt_proj_0 (FStar.Seq.Base.length uu___456 @x0 @x2))))))
                         :qid @query.6)))
                      :qid @query.5))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(392,4-392,25)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=FStar.Seq.Permutation.fsti(46,10-54,52); use=FStar.Seq.Permutation.fst(392,4-392,25)
           (iff
            ;; def=FStar.Seq.Permutation.fsti(46,11-46,33); use=FStar.Seq.Permutation.fst(392,4-392,25)
            (Valid
             ;; def=FStar.Seq.Permutation.fsti(46,11-46,33); use=FStar.Seq.Permutation.fst(392,4-392,25)
             (FStar.Seq.Permutation.is_permutation uu___456 @x0 @x1 @x2 @x4))
            ;; def=FStar.Seq.Permutation.fsti(48,11-54,51); use=FStar.Seq.Permutation.fst(392,4-392,25)
            (and
             ;; def=FStar.Seq.Permutation.fsti(48,11-48,41); use=FStar.Seq.Permutation.fst(392,4-392,25)
             (= (FStar.Seq.Base.length uu___456 @x0 @x1) (FStar.Seq.Base.length uu___456 @x0 @x2))
             ;; def=FStar.Seq.Permutation.fsti(50,11-51,35); use=FStar.Seq.Permutation.fst(392,4-392,25)
             (forall ((@x6 Term) (@x7 Term))
              (! (implies
                (and
                 (HasType
                  @x6
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___456 @x0 @x1)))
                 (HasType
                  @x7
                  (FStar.IntegerIntervals.under (FStar.Seq.Base.length uu___456 @x0 @x1)))
                 ;; def=FStar.Seq.Permutation.fsti(51,13-51,19); use=FStar.Seq.Permutation.fst(392,4-392,25)
                 (not (= @x6 @x7)))
                ;; def=FStar.Seq.Permutation.fsti(51,24-51,34); use=FStar.Seq.Permutation.fst(392,4-392,25)
                (not (= (ApplyTT @x4 @x6) (ApplyTT @x4 @x7))))
               :pattern ((ApplyTT @x4 @x6) (ApplyTT @x4 @x7))
               :qid @query.8))
             ;; def=FStar.Seq.Permutation.fsti(53,11-54,51); use=FStar.Seq.Permutation.fst(392,4-392,25)
             (forall ((@x6 Term))
              (! (implies
                (HasType @x6 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 uu___456 @x0 @x1))
                ;; def=FStar.Seq.Permutation.fsti(54,14-54,50); use=FStar.Seq.Permutation.fst(392,4-392,25)
                (=
                 (FStar.Seq.Base.index uu___456 @x0 @x1 @x6)
                 (FStar.Seq.Base.index uu___456 @x0 @x2 (ApplyTT @x4 @x6))))
               :pattern ((FStar.Seq.Base.index uu___456 @x0 @x2 (ApplyTT @x4 @x6)))
               :qid @query.9)))))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
          (and
           ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(393,32-393,34)
           (or
            label_5
            ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(393,32-393,34)
            (not (= (FStar.Seq.Base.length uu___456 @x0 @x1) (BoxInt 0))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 (FStar.Seq.Base.seq uu___456 @x0))
               ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Permutation.fst(392,4-401,6)
               (= @x1 @x6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___456 @x1 @x0))
                  ;; def=FStar.Seq.Permutation.fst(393,8-393,34); use=FStar.Seq.Permutation.fst(393,8-393,34)
                  (= (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1) @x7))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
                 (and
                  ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(390,35-390,37)
                  (or
                   label_6
                   ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(392,34-401,6)
                   (not (= (FStar.Seq.Base.length uu___456 @x0 @x1) (BoxInt 0))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,34-401,6)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 (FStar.Seq.Base.seq uu___456 @x0))
                      ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Permutation.fst(392,34-401,6)
                      (= @x1 @x8))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,34-401,6)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___456 @x1 @x0))
                         ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(392,34-401,6)
                         (= (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1) @x9))
                        ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(392,34-401,6)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType
                             @x10
                             (Tm_refine_b372a24d89856fd2323cc7a66e574377 uu___456 @x1 @x0))
                            ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(392,34-401,6)
                            (= @x10 (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1))
                            ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Permutation.fst(392,34-401,6)
                            (= (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1) @x10))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,34-401,6)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 (FStar.Seq.Base.seq uu___456 @x0))
                               ;; def=FStar.Seq.Permutation.fsti(57,23-57,25); use=FStar.Seq.Permutation.fst(392,34-401,6)
                               (=
                                (FStar.Pervasives.Native.fst
                                 uu___456
                                 uu___456
                                 (FStar.Seq.Base.seq uu___456 @x0)
                                 @x0
                                 (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1))
                                @x11))
                              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,34-401,6)
                              (and
                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(391,38-391,57)
                               (or
                                label_7
                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                (BoxBool_proj_0
                                 (FStar.IntegerIntervals.interval_condition
                                  (BoxInt 0)
                                  (FStar.Seq.Base.length uu___456 @x0 @x1)
                                  (Prims.op_Subtraction
                                   (FStar.Seq.Base.length uu___456 @x0 @x1)
                                   (BoxInt 1)))))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(392,34-401,6)
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType
                                    @x12
                                    (FStar.IntegerIntervals.under
                                     (FStar.Seq.Base.length uu___456 @x0 @x1)))
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                   (=
                                    @x12
                                    (Prims.op_Subtraction
                                     (FStar.Seq.Base.length uu___456 @x0 @x1)
                                     (BoxInt 1))))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x13
                                       (FStar.IntegerIntervals.under
                                        (FStar.Seq.Base.length uu___456 @x0 @x1)))
                                      ;; def=FStar.Seq.Permutation.fst(380,26-391,58); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                      (=
                                       (ApplyTT
                                        @x4
                                        (Prims.op_Subtraction
                                         (FStar.Seq.Base.length uu___456 @x0 @x1)
                                         (BoxInt 1)))
                                       @x13)
                                      ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                      (BoxBool_proj_0
                                       (FStar.IntegerIntervals.interval_condition
                                        (BoxInt 0)
                                        (FStar.Seq.Base.length uu___456 @x0 @x1)
                                        (ApplyTT
                                         @x4
                                         (Prims.op_Subtraction
                                          (FStar.Seq.Base.length uu___456 @x0 @x1)
                                          (BoxInt 1))))))
                                     ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                     (and
                                      ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(391,35-391,58)
                                      (or
                                       label_8
                                       ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                       (>=
                                        (BoxInt_proj_0
                                         (ApplyTT
                                          @x4
                                          (Prims.op_Subtraction
                                           (FStar.Seq.Base.length uu___456 @x0 @x1)
                                           (BoxInt 1))))
                                        (BoxInt_proj_0 (BoxInt 0))))
                                      ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(391,35-391,58)
                                      (or
                                       label_9
                                       ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(392,34-401,6)
                                       (<
                                        (BoxInt_proj_0
                                         (ApplyTT
                                          @x4
                                          (Prims.op_Subtraction
                                           (FStar.Seq.Base.length uu___456 @x0 @x1)
                                           (BoxInt 1))))
                                        (BoxInt_proj_0 (FStar.Seq.Base.length uu___456 @x0 @x2))))))
                                    :qid @query.17)))
                                 :qid @query.16))))
                             :qid @query.15)))
                          :qid @query.14)))
                       :qid @query.13)))
                    :qid @query.12))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(392,4-401,6)
                  (forall ((@x8 Term))
                   (! (implies
                     (HasType @x8 (FStar.Seq.Base.seq uu___456 @x0))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(392,4-401,6)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 @x0)
                         ;; def=FStar.Seq.Permutation.fst(393,8-393,17); use=FStar.Seq.Permutation.fst(393,8-393,17)
                         (=
                          @x7
                          (FStar.Pervasives.Native.Mktuple2
                           uu___456
                           uu___456
                           (FStar.Seq.Base.seq uu___456 @x0)
                           @x0
                           @x8
                           @x9)))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(392,4-401,6)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.nat)
                            ;; def=FStar.Seq.Permutation.fst(394,8-394,26); use=FStar.Seq.Permutation.fst(394,8-394,26)
                            (= (FStar.Seq.Base.length uu___456 @x0 @x8) @x10))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
                           (and
                            ;; def=FStar.Seq.Permutation.fst(392,4-401,6); use=FStar.Seq.Permutation.fst(392,4-401,6)
                            (forall ((@x11 Term))
                             (! (implies
                               (HasType @x11 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x10))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(397,9-397,43)
                               (and
                                (implies
                                 ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(397,14-397,15)
                                 (and
                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,14-397,15)
                                  (>= (BoxInt_proj_0 @x11) (BoxInt_proj_0 (BoxInt 0)))
                                  ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(397,14-397,15)
                                  (< (BoxInt_proj_0 @x11) (BoxInt_proj_0 @x10)))
                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,14-397,15)
                                 (or
                                  label_10
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,14-397,15)
                                  (BoxBool_proj_0
                                   (FStar.IntegerIntervals.interval_condition
                                    (BoxInt 0)
                                    (FStar.Seq.Base.length uu___456 @x0 @x1)
                                    @x11))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                (forall ((@x12 Term))
                                 (! (implies
                                   (and
                                    (HasType @x12 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x10))
                                    ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                    (= @x11 @x12))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x13
                                        (FStar.IntegerIntervals.under
                                         (FStar.Seq.Base.length uu___456 @x0 @x1)))
                                       ;; def=FStar.Seq.Permutation.fsti(39,53-39,73); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                       (= (ApplyTT @x4 @x11) @x13))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                      (forall ((@x14 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x14
                                           (FStar.IntegerIntervals.under
                                            (FStar.Seq.Base.length uu___456 @x0 @x1)))
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                          (= @x14 (ApplyTT @x4 @x11))
                                          ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                          (= (ApplyTT @x4 @x11) @x14))
                                         ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                         (and
                                          (implies
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,20-397,21)
                                           (>= (BoxInt_proj_0 @x10) (BoxInt_proj_0 (BoxInt 0)))
                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,20-397,21)
                                           (or
                                            label_11
                                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,20-397,21)
                                            (BoxBool_proj_0
                                             (FStar.IntegerIntervals.interval_condition
                                              (BoxInt 0)
                                              (FStar.Seq.Base.length uu___456 @x0 @x1)
                                              @x10))))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                          (forall ((@x15 Term))
                                           (! (implies
                                             (and
                                              (HasType @x15 Prims.nat)
                                              ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                              (= @x10 @x15))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                             (forall ((@x16 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x16
                                                  (FStar.IntegerIntervals.under
                                                   (FStar.Seq.Base.length uu___456 @x0 @x1)))
                                                 ;; def=FStar.Seq.Permutation.fsti(39,53-39,73); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                 (= (ApplyTT @x4 @x10) @x16))
                                                ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                (forall ((@x17 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x17
                                                     (FStar.IntegerIntervals.under
                                                      (FStar.Seq.Base.length uu___456 @x0 @x1)))
                                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                    (= @x17 (ApplyTT @x4 @x10))
                                                    ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                    (= (ApplyTT @x4 @x10) @x17))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                   (forall ((@x18 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x18 Prims.bool)
                                                       ;; def=FStar.Seq.Permutation.fst(397,12-397,21); use=FStar.Seq.Permutation.fst(397,12-397,21)
                                                       (=
                                                        (Prims.op_LessThan
                                                         (ApplyTT @x4 @x11)
                                                         (ApplyTT @x4 @x10))
                                                        @x18))
                                                      ;; def=FStar.Seq.Permutation.fst(392,4-401,6); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                                      (forall ((@x19 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x19
                                                           (Prims.pure_post
                                                            U_zero
                                                            (Tm_refine_c1424615841f28cac7fc34e92b7ff33c
                                                             @x10)))
                                                          ;; def=Prims.fst(368,29-368,90); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                          (forall ((@x20 Term))
                                                           (! ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                            (Valid
                                                             ;; def=Prims.fst(368,86-368,89); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                             (ApplyTT @x19 @x20))
                                                            :pattern ((ApplyTT @x19 @x20))
                                                            :qid @query.30)))
                                                         ;; def=Prims.fst(355,2-355,39); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                         (and
                                                          (implies
                                                           ;; def=FStar.Seq.Permutation.fst(397,12-397,21); use=FStar.Seq.Permutation.fst(397,12-397,21)
                                                           (=
                                                            (Prims.op_LessThan
                                                             (ApplyTT @x4 @x11)
                                                             (ApplyTT @x4 @x10))
                                                            (BoxBool true))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                           (and
                                                            (implies
                                                             ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(397,29-397,30)
                                                             (and
                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,29-397,30)
                                                              (>=
                                                               (BoxInt_proj_0 @x11)
                                                               (BoxInt_proj_0 (BoxInt 0)))
                                                              ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(397,29-397,30)
                                                              (<
                                                               (BoxInt_proj_0 @x11)
                                                               (BoxInt_proj_0 @x10)))
                                                             ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,29-397,30)
                                                             (or
                                                              label_12
                                                              ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,29-397,30)
                                                              (BoxBool_proj_0
                                                               (FStar.IntegerIntervals.interval_condition
                                                                (BoxInt 0)
                                                                (FStar.Seq.Base.length
                                                                 uu___456
                                                                 @x0
                                                                 @x1)
                                                                @x11))))
                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                            (forall ((@x20 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x20
                                                                 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c
                                                                  @x10))
                                                                ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                (= @x11 @x20))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                               (forall ((@x21 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x21
                                                                    (FStar.IntegerIntervals.under
                                                                     (FStar.Seq.Base.length
                                                                      uu___456
                                                                      @x0
                                                                      @x1)))
                                                                   ;; def=FStar.Seq.Permutation.fst(396,10-397,30); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                   (= (ApplyTT @x4 @x11) @x21)
                                                                   ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,27-397,30)
                                                                   (BoxBool_proj_0
                                                                    (FStar.IntegerIntervals.interval_condition
                                                                     (BoxInt 0)
                                                                     (FStar.Seq.Base.length
                                                                      uu___456
                                                                      @x0
                                                                      @x1)
                                                                     (ApplyTT @x4 @x11))))
                                                                  ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(397,27-397,30)
                                                                  (and
                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,27-397,30)
                                                                   (or
                                                                    label_13
                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,27-397,30)
                                                                    (>=
                                                                     (BoxInt_proj_0
                                                                      (ApplyTT @x4 @x11))
                                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                                   ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(397,27-397,30)
                                                                   (or
                                                                    label_14
                                                                    ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(397,27-397,30)
                                                                    (<
                                                                     (BoxInt_proj_0
                                                                      (ApplyTT @x4 @x11))
                                                                     (BoxInt_proj_0 @x10)))))
                                                                 :qid @query.32)))
                                                              :qid @query.31))))
                                                          (implies
                                                           ;; def=Prims.fst(355,19-355,21); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                           (not
                                                            ;; def=FStar.Seq.Permutation.fst(397,12-397,21); use=FStar.Seq.Permutation.fst(397,12-397,21)
                                                            (=
                                                             (Prims.op_LessThan
                                                              (ApplyTT @x4 @x11)
                                                              (ApplyTT @x4 @x10))
                                                             (BoxBool true)))
                                                           ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                           (forall ((@x20 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x20 Prims.bool)
                                                               ;; def=FStar.Seq.Permutation.fst(397,12-397,43); use=FStar.Seq.Permutation.fst(397,12-397,43)
                                                               (=
                                                                (Prims.op_LessThan
                                                                 (ApplyTT @x4 @x11)
                                                                 (ApplyTT @x4 @x10))
                                                                @x20))
                                                              ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                              (and
                                                               (implies
                                                                ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(397,38-397,39)
                                                                (and
                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,38-397,39)
                                                                 (>=
                                                                  (BoxInt_proj_0 @x11)
                                                                  (BoxInt_proj_0 (BoxInt 0)))
                                                                 ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(397,38-397,39)
                                                                 (<
                                                                  (BoxInt_proj_0 @x11)
                                                                  (BoxInt_proj_0 @x10)))
                                                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,38-397,39)
                                                                (or
                                                                 label_15
                                                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(397,38-397,39)
                                                                 (BoxBool_proj_0
                                                                  (FStar.IntegerIntervals.interval_condition
                                                                   (BoxInt 0)
                                                                   (FStar.Seq.Base.length
                                                                    uu___456
                                                                    @x0
                                                                    @x1)
                                                                   @x11))))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                               (forall ((@x21 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x21
                                                                    (Tm_refine_c1424615841f28cac7fc34e92b7ff33c
                                                                     @x10))
                                                                   ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                   (= @x11 @x21))
                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                  (forall ((@x22 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType
                                                                       @x22
                                                                       (FStar.IntegerIntervals.under
                                                                        (FStar.Seq.Base.length
                                                                         uu___456
                                                                         @x0
                                                                         @x1)))
                                                                      ;; def=FStar.Seq.Permutation.fsti(39,53-39,73); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                      (= (ApplyTT @x4 @x11) @x22))
                                                                     ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                     (forall ((@x23 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType
                                                                          @x23
                                                                          (FStar.IntegerIntervals.under
                                                                           (FStar.Seq.Base.length
                                                                            uu___456
                                                                            @x0
                                                                            @x1)))
                                                                         ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                         (= @x23 (ApplyTT @x4 @x11))
                                                                         ;; def=FStar.Seq.Permutation.fst(397,9-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                         (= (ApplyTT @x4 @x11) @x23))
                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                        (forall ((@x24 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType @x24 Prims.int)
                                                                            ;; def=FStar.Seq.Permutation.fst(396,10-397,43); use=FStar.Seq.Permutation.fst(397,9-397,43)
                                                                            (=
                                                                             (Prims.op_Subtraction
                                                                              (ApplyTT @x4 @x11)
                                                                              (BoxInt 1))
                                                                             @x24))
                                                                           ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(397,36-397,43)
                                                                           (and
                                                                            ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,36-397,43)
                                                                            (or
                                                                             label_16
                                                                             ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(397,36-397,43)
                                                                             (>=
                                                                              (BoxInt_proj_0
                                                                               (Prims.op_Subtraction
                                                                                (ApplyTT @x4 @x11)
                                                                                (BoxInt 1)))
                                                                              (BoxInt_proj_0
                                                                               (BoxInt 0))))
                                                                            ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(397,36-397,43)
                                                                            (or
                                                                             label_17
                                                                             ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(397,36-397,43)
                                                                             (<
                                                                              (BoxInt_proj_0
                                                                               (Prims.op_Subtraction
                                                                                (ApplyTT @x4 @x11)
                                                                                (BoxInt 1)))
                                                                              (BoxInt_proj_0 @x10)))))
                                                                          :qid @query.37)))
                                                                       :qid @query.36)))
                                                                    :qid @query.35)))
                                                                 :qid @query.34))))
                                                             :qid @query.33)))))
                                                        :qid @query.29)))
                                                     :qid @query.28)))
                                                  :qid @query.27)))
                                               :qid @query.26)))
                                            :qid @query.25))))
                                        :qid @query.24)))
                                     :qid @query.23)))
                                  :qid @query.22))))
                              :qid @query.21))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 (Tm_arrow_303cbbd3e5440402132209adcf558565 @x10))
                                ;; def=FStar.Seq.Permutation.fst(395,8-397,43); use=FStar.Seq.Permutation.fst(395,8-397,43)
                                (= (Tm_abs_90774381be4c887582caa4c0bab5e1c0 @x10 @x4) @x11))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
                               (and
                                (implies
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(399,32-399,33)
                                 (>= (BoxInt_proj_0 @x10) (BoxInt_proj_0 (BoxInt 0)))
                                 ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(399,32-399,33)
                                 (or
                                  label_18
                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(399,32-399,33)
                                  (BoxBool_proj_0
                                   (FStar.IntegerIntervals.interval_condition
                                    (BoxInt 0)
                                    (FStar.Seq.Base.length uu___456 @x0 @x1)
                                    @x10))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                (forall ((@x12 Term))
                                 (! (implies
                                   (and
                                    (HasType @x12 Prims.nat)
                                    ;; def=FStar.Seq.Permutation.fst(392,4-401,6); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                    (= @x10 @x12))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                   (forall ((@x13 Term))
                                    (! (implies
                                      (and
                                       (HasType
                                        @x13
                                        (FStar.IntegerIntervals.under
                                         (FStar.Seq.Base.length uu___456 @x0 @x1)))
                                       ;; def=FStar.Seq.Permutation.fst(380,26-399,34); use=FStar.Seq.Permutation.fst(399,17-399,34)
                                       (= (ApplyTT @x4 @x10) @x13))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                      (and
                                       (implies
                                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(399,29-399,34)
                                        (BoxBool_proj_0
                                         (FStar.IntegerIntervals.interval_condition
                                          (BoxInt 0)
                                          (FStar.Seq.Base.length uu___456 @x0 @x1)
                                          (ApplyTT @x4 @x10)))
                                        ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(399,29-399,34)
                                        (and
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(399,29-399,34)
                                         (or
                                          label_19
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(399,29-399,34)
                                          (>=
                                           (BoxInt_proj_0 (ApplyTT @x4 @x10))
                                           (BoxInt_proj_0 (BoxInt 0))))
                                         ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(399,29-399,34)
                                         (or
                                          label_20
                                          ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(399,29-399,34)
                                          (<
                                           (BoxInt_proj_0 (ApplyTT @x4 @x10))
                                           (BoxInt_proj_0 (FStar.Seq.Base.length uu___456 @x0 @x2))))))
                                       ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x14
                                            (Tm_refine_160fe7faad9a466b3cae8455bac5be60
                                             uu___456
                                             @x0
                                             @x2))
                                           ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                           (= @x14 (ApplyTT @x4 @x10))
                                           ;; def=FStar.Seq.Permutation.fst(380,27-399,34); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                           (= (ApplyTT @x4 @x10) @x14))
                                          ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                          (forall ((@x15 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x15
                                               (FStar.Pervasives.Native.tuple2
                                                uu___456
                                                uu___456
                                                @x0
                                                (FStar.Seq.Base.seq uu___456 @x0)))
                                              ;; def=FStar.Seq.Permutation.fst(399,8-399,34); use=FStar.Seq.Permutation.fst(399,8-399,34)
                                              (=
                                               (FStar.Seq.Permutation.remove_i
                                                uu___456
                                                @x0
                                                @x2
                                                (ApplyTT @x4 @x10))
                                               @x15))
                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                             (and
                                              ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(390,35-390,37)
                                              (or
                                               label_21
                                               ;; def=FStar.Seq.Properties.fsti(365,31-365,44); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                               (not
                                                (=
                                                 (FStar.Seq.Base.length uu___456 @x0 @x1)
                                                 (BoxInt 0))))
                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x16 (FStar.Seq.Base.seq uu___456 @x0))
                                                  ;; def=FStar.Seq.Properties.fsti(365,23-365,24); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                  (= @x1 @x16))
                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                 (forall ((@x17 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x17
                                                      (Tm_refine_b372a24d89856fd2323cc7a66e574377
                                                       uu___456
                                                       @x1
                                                       @x0))
                                                     ;; def=FStar.Seq.Properties.fsti(365,53-365,95); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                     (=
                                                      (FStar.Seq.Properties.un_snoc uu___456 @x0 @x1)
                                                      @x17))
                                                    ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                    (forall ((@x18 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x18
                                                         (Tm_refine_b372a24d89856fd2323cc7a66e574377
                                                          uu___456
                                                          @x1
                                                          @x0))
                                                        ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                        (=
                                                         @x18
                                                         (FStar.Seq.Properties.un_snoc
                                                          uu___456
                                                          @x0
                                                          @x1))
                                                        ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                        (=
                                                         (FStar.Seq.Properties.un_snoc
                                                          uu___456
                                                          @x0
                                                          @x1)
                                                         @x18))
                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                       (forall ((@x19 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x19
                                                            (FStar.Seq.Base.seq uu___456 @x0))
                                                           ;; def=FStar.Seq.Permutation.fsti(57,23-57,25); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                           (=
                                                            (FStar.Pervasives.Native.fst
                                                             uu___456
                                                             uu___456
                                                             (FStar.Seq.Base.seq uu___456 @x0)
                                                             @x0
                                                             (FStar.Seq.Properties.un_snoc
                                                              uu___456
                                                              @x0
                                                              @x1))
                                                            @x19))
                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                          (and
                                                           ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(391,38-391,57)
                                                           (or
                                                            label_22
                                                            ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                            (BoxBool_proj_0
                                                             (FStar.IntegerIntervals.interval_condition
                                                              (BoxInt 0)
                                                              (FStar.Seq.Base.length
                                                               uu___456
                                                               @x0
                                                               @x1)
                                                              (Prims.op_Subtraction
                                                               (FStar.Seq.Base.length
                                                                uu___456
                                                                @x0
                                                                @x1)
                                                               (BoxInt 1)))))
                                                           ;; def=Prims.fst(322,2-322,58); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                           (forall ((@x20 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x20
                                                                (FStar.IntegerIntervals.under
                                                                 (FStar.Seq.Base.length
                                                                  uu___456
                                                                  @x0
                                                                  @x1)))
                                                               ;; def=Prims.fst(322,26-322,41); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                               (=
                                                                @x20
                                                                (Prims.op_Subtraction
                                                                 (FStar.Seq.Base.length
                                                                  uu___456
                                                                  @x0
                                                                  @x1)
                                                                 (BoxInt 1))))
                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                              (forall ((@x21 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x21
                                                                   (FStar.IntegerIntervals.under
                                                                    (FStar.Seq.Base.length
                                                                     uu___456
                                                                     @x0
                                                                     @x1)))
                                                                  ;; def=FStar.Seq.Permutation.fst(380,26-391,58); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                                  (=
                                                                   (ApplyTT
                                                                    @x4
                                                                    (Prims.op_Subtraction
                                                                     (FStar.Seq.Base.length
                                                                      uu___456
                                                                      @x0
                                                                      @x1)
                                                                     (BoxInt 1)))
                                                                   @x21)
                                                                  ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                                  (BoxBool_proj_0
                                                                   (FStar.IntegerIntervals.interval_condition
                                                                    (BoxInt 0)
                                                                    (FStar.Seq.Base.length
                                                                     uu___456
                                                                     @x0
                                                                     @x1)
                                                                    (ApplyTT
                                                                     @x4
                                                                     (Prims.op_Subtraction
                                                                      (FStar.Seq.Base.length
                                                                       uu___456
                                                                       @x0
                                                                       @x1)
                                                                      (BoxInt 1))))))
                                                                 ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                                 (and
                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(391,35-391,58)
                                                                  (or
                                                                   label_23
                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                                   (>=
                                                                    (BoxInt_proj_0
                                                                     (ApplyTT
                                                                      @x4
                                                                      (Prims.op_Subtraction
                                                                       (FStar.Seq.Base.length
                                                                        uu___456
                                                                        @x0
                                                                        @x1)
                                                                       (BoxInt 1))))
                                                                    (BoxInt_proj_0 (BoxInt 0))))
                                                                  ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(391,35-391,58)
                                                                  (or
                                                                   label_24
                                                                   ;; def=FStar.Seq.Permutation.fst(380,33-380,49); use=FStar.Seq.Permutation.fst(398,6-401,6)
                                                                   (<
                                                                    (BoxInt_proj_0
                                                                     (ApplyTT
                                                                      @x4
                                                                      (Prims.op_Subtraction
                                                                       (FStar.Seq.Base.length
                                                                        uu___456
                                                                        @x0
                                                                        @x1)
                                                                       (BoxInt 1))))
                                                                    (BoxInt_proj_0
                                                                     (FStar.Seq.Base.length
                                                                      uu___456
                                                                      @x0
                                                                      @x2))))))
                                                                :qid @query.48)))
                                                             :qid @query.47))))
                                                         :qid @query.46)))
                                                      :qid @query.45)))
                                                   :qid @query.44)))
                                                :qid @query.43))
                                              ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                              (forall ((@x16 Term))
                                               (! (implies
                                                 (HasType @x16 @x0)
                                                 ;; def=Prims.fst(381,28-381,49); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                                 (forall ((@x17 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x17 (FStar.Seq.Base.seq uu___456 @x0))
                                                     ;; def=FStar.Seq.Permutation.fst(399,8-399,14); use=FStar.Seq.Permutation.fst(399,8-399,14)
                                                     (=
                                                      @x15
                                                      (FStar.Pervasives.Native.Mktuple2
                                                       uu___456
                                                       uu___456
                                                       @x0
                                                       (FStar.Seq.Base.seq uu___456 @x0)
                                                       @x16
                                                       @x17)))
                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                                    (and
                                                     ;; def=FStar.Seq.Permutation.fst(400,41-400,43); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x18 Prims.int)
                                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                         (BoxBool_proj_0
                                                          (FStar.IntegerIntervals.interval_condition
                                                           (BoxInt 0)
                                                           (FStar.Seq.Base.length uu___456 @x0 @x8)
                                                           @x18)))
                                                        ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                        (and
                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                         (or
                                                          label_25
                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                          (>=
                                                           (BoxInt_proj_0 @x18)
                                                           (BoxInt_proj_0 (BoxInt 0))))
                                                         ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                         (or
                                                          label_26
                                                          ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                          (<
                                                           (BoxInt_proj_0 @x18)
                                                           (BoxInt_proj_0 @x10)))))
                                                       :qid @query.51))
                                                     ;; def=FStar.Seq.Permutation.fst(400,41-400,43); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                     (forall ((@x18 Term) (@x19 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x18
                                                          (Tm_refine_c1424615841f28cac7fc34e92b7ff33c
                                                           @x10))
                                                         (HasType @x19 Prims.int)
                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                         (>=
                                                          (BoxInt_proj_0 @x19)
                                                          (BoxInt_proj_0 (BoxInt 0)))
                                                         ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                         (<
                                                          (BoxInt_proj_0 @x19)
                                                          (BoxInt_proj_0 @x10)))
                                                        ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                        (or
                                                         label_27
                                                         ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(400,41-400,43)
                                                         (BoxBool_proj_0
                                                          (FStar.IntegerIntervals.interval_condition
                                                           (BoxInt 0)
                                                           (FStar.Seq.Base.length uu___456 @x0 @x8)
                                                           @x19))))
                                                       :qid @query.52))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                                     (forall ((@x18 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x18
                                                          (Tm_arrow_303cbbd3e5440402132209adcf558565
                                                           @x10))
                                                         ;; def=FStar.Seq.Permutation.fst(33,58-395,10); use=FStar.Seq.Permutation.fst(392,4-401,6)
                                                         (= @x11 @x18))
                                                        ;; def=Prims.fst(409,36-409,97); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                        (forall ((@x19 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x19 Prims.unit)
                                                            ;; def=FStar.Seq.Permutation.fst(34,10-41,52); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                            (iff
                                                             ;; def=FStar.Seq.Permutation.fst(34,11-34,33); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                             (Valid
                                                              ;; def=FStar.Seq.Permutation.fst(34,11-34,33); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                              (FStar.Seq.Permutation.is_permutation
                                                               uu___456
                                                               @x0
                                                               @x8
                                                               @x17
                                                               @x11))
                                                             ;; def=FStar.Seq.Permutation.fst(36,11-41,51); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                             (and
                                                              ;; def=FStar.Seq.Permutation.fst(36,11-36,41); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                              (=
                                                               (FStar.Seq.Base.length
                                                                uu___456
                                                                @x0
                                                                @x8)
                                                               (FStar.Seq.Base.length
                                                                uu___456
                                                                @x0
                                                                @x17))
                                                              ;; def=FStar.Seq.Permutation.fst(38,11-38,46); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                              (forall ((@x20 Term) (@x21 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x20
                                                                   (FStar.IntegerIntervals.under
                                                                    (FStar.Seq.Base.length
                                                                     uu___456
                                                                     @x0
                                                                     @x8)))
                                                                  (HasType
                                                                   @x21
                                                                   (FStar.IntegerIntervals.under
                                                                    (FStar.Seq.Base.length
                                                                     uu___456
                                                                     @x0
                                                                     @x8)))
                                                                  ;; def=FStar.Seq.Permutation.fst(38,24-38,30); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                                  (not (= @x20 @x21)))
                                                                 ;; def=FStar.Seq.Permutation.fst(38,35-38,45); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                                 (not
                                                                  (=
                                                                   (ApplyTT @x11 @x20)
                                                                   (ApplyTT @x11 @x21))))
                                                                :qid @query.55))
                                                              ;; def=FStar.Seq.Permutation.fst(40,11-41,51); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                              (forall ((@x20 Term))
                                                               (! (implies
                                                                 (HasType
                                                                  @x20
                                                                  (Tm_refine_160fe7faad9a466b3cae8455bac5be60
                                                                   uu___456
                                                                   @x0
                                                                   @x8))
                                                                 ;; def=FStar.Seq.Permutation.fst(41,14-41,50); use=FStar.Seq.Permutation.fst(400,4-400,32)
                                                                 (=
                                                                  (FStar.Seq.Base.index
                                                                   uu___456
                                                                   @x0
                                                                   @x8
                                                                   @x20)
                                                                  (FStar.Seq.Base.index
                                                                   uu___456
                                                                   @x0
                                                                   @x17
                                                                   (ApplyTT @x11 @x20))))
                                                                :qid @query.56)))))
                                                           ;; def=FStar.Seq.Permutation.fsti(58,19-58,41); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                           (and
                                                            ;; def=FStar.Seq.Permutation.fst(401,4-401,6); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                            (forall ((@x20 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x20 Prims.int)
                                                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                (BoxBool_proj_0
                                                                 (FStar.IntegerIntervals.interval_condition
                                                                  (BoxInt 0)
                                                                  (FStar.Seq.Base.length
                                                                   uu___456
                                                                   @x0
                                                                   (FStar.Pervasives.Native.fst
                                                                    uu___456
                                                                    uu___456
                                                                    (FStar.Seq.Base.seq uu___456 @x0)
                                                                    @x0
                                                                    (FStar.Seq.Properties.un_snoc
                                                                     uu___456
                                                                     @x0
                                                                     @x1)))
                                                                  @x20)))
                                                               ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                               (and
                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                (or
                                                                 label_28
                                                                 ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                 (>=
                                                                  (BoxInt_proj_0 @x20)
                                                                  (BoxInt_proj_0 (BoxInt 0))))
                                                                ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                (or
                                                                 label_29
                                                                 ;; def=FStar.Seq.Permutation.fst(395,19-395,24); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                 (<
                                                                  (BoxInt_proj_0 @x20)
                                                                  (BoxInt_proj_0 @x10)))))
                                                              :qid @query.57))
                                                            ;; def=FStar.Seq.Permutation.fst(401,4-401,6); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                            (forall ((@x20 Term) (@x21 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x20
                                                                 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c
                                                                  @x10))
                                                                (HasType @x21 Prims.int)
                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                (>=
                                                                 (BoxInt_proj_0 @x21)
                                                                 (BoxInt_proj_0 (BoxInt 0)))
                                                                ;; def=FStar.Seq.Permutation.fst(396,17-396,22); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                (<
                                                                 (BoxInt_proj_0 @x21)
                                                                 (BoxInt_proj_0 @x10)))
                                                               ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                               (or
                                                                label_30
                                                                ;; def=FStar.IntegerIntervals.fst(38,53-38,77); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                                (BoxBool_proj_0
                                                                 (FStar.IntegerIntervals.interval_condition
                                                                  (BoxInt 0)
                                                                  (FStar.Seq.Base.length
                                                                   uu___456
                                                                   @x0
                                                                   (FStar.Pervasives.Native.fst
                                                                    uu___456
                                                                    uu___456
                                                                    (FStar.Seq.Base.seq uu___456 @x0)
                                                                    @x0
                                                                    (FStar.Seq.Properties.un_snoc
                                                                     uu___456
                                                                     @x0
                                                                     @x1)))
                                                                  @x21))))
                                                              :qid @query.58))
                                                            ;; def=FStar.Seq.Permutation.fsti(58,19-58,41); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                            (or
                                                             label_31
                                                             ;; def=FStar.Seq.Permutation.fsti(58,19-58,41); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                             (Valid
                                                              ;; def=FStar.Seq.Permutation.fsti(58,19-58,41); use=FStar.Seq.Permutation.fst(401,4-401,6)
                                                              (FStar.Seq.Permutation.is_permutation
                                                               uu___456
                                                               @x0
                                                               (FStar.Pervasives.Native.fst
                                                                uu___456
                                                                uu___456
                                                                (FStar.Seq.Base.seq uu___456 @x0)
                                                                @x0
                                                                (FStar.Seq.Properties.un_snoc
                                                                 uu___456
                                                                 @x0
                                                                 @x1))
                                                               (FStar.Pervasives.Native.snd
                                                                uu___456
                                                                uu___456
                                                                @x0
                                                                (FStar.Seq.Base.seq uu___456 @x0)
                                                                (FStar.Seq.Permutation.remove_i
                                                                 uu___456
                                                                 @x0
                                                                 @x2
                                                                 (ApplyTT
                                                                  @x4
                                                                  (Prims.op_Subtraction
                                                                   (FStar.Seq.Base.length
                                                                    uu___456
                                                                    @x0
                                                                    @x1)
                                                                   (BoxInt 1)))))
                                                               @x11)))))
                                                          :qid @query.54)))
                                                       :qid @query.53))))
                                                   :qid @query.50)))
                                                :qid @query.49))))
                                            :qid @query.42)))
                                         :qid @query.41))))
                                     :qid @query.40)))
                                  :qid @query.39))))
                              :qid @query.38))))
                          :qid @query.20)))
                       :qid @query.19)))
                    :qid @query.18))))
                :qid @query.11)))
             :qid @query.10))))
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

; QUERY ID: (FStar.Seq.Permutation.shift_perm', 1)
; STATUS: unsat
