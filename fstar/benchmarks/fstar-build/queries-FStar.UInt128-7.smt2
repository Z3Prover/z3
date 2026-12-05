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

(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.BitVector.shift_left_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.shift_right_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.zero_vec (Term) Term)
(declare-fun FStar.Pervasives.ambient (Universe Term Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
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
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.from_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.from_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.shift_left (Term Term Term) Term)
(declare-fun FStar.UInt.shift_right (Term Term Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
; Constructor
(declare-fun FStar.UInt128.Mkuint128 (Term Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@high (Term) Term)
; Projector
(declare-fun FStar.UInt128.Mkuint128_@low (Term) Term)
(declare-fun FStar.UInt128.n (Dummy_sort) Term)
(declare-fun FStar.UInt128.t (Dummy_sort) Term)
(declare-fun FStar.UInt128.u32_64 (Dummy_sort) Term)
; Constructor
(declare-fun FStar.UInt128.uint128 () Term)
(declare-fun FStar.UInt128.uu___0 () Term)
(declare-fun FStar.UInt128.uu___1 () Term)
(declare-fun FStar.UInt32.sub (Term Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun FStar.UInt64.add (Term Term) Term)
(declare-fun FStar.UInt64.shift_left (Term Term) Term)
(declare-fun FStar.UInt64.shift_right (Term Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 (Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_34425c23b534b8a294f8f063dd9faa4b (Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_6ccf0869e6825997ab860bb25791c11f (Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_aa4b3d268075d84252df525db1f85524 (Term Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_bc552b2c624e2add758b3ac761c0c563 (Term Term) Term)
(declare-fun Tm_refine_c0ec47abc53a2509e744dad22ccf8191 (Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66 () Term)
(declare-fun Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 (Term Term) Term)
(declare-fun Tm_refine_ebf0af240d826e12ec6c1570ad81631c (Term Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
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
; Discriminator definition
(define-fun is-FStar.UInt128.Mkuint128 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 239)
  (=
   __@x0
   (FStar.UInt128.Mkuint128
    (FStar.UInt128.Mkuint128_@low __@x0)
    (FStar.UInt128.Mkuint128_@high __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.from_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.to_vec @x0 @x1) (FStar.UInt.to_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.UInt.to_vec.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.from_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.from_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.UInt.to_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.UInt.to_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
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
; Assumption: FStar.UInt128.uint128__uu___haseq
;;; Fact-ids: Name FStar.UInt128.uint128__uu___haseq; Namespace FStar.UInt128
(assert
 (! (Valid (Prims.hasEq U_zero FStar.UInt128.uint128))
  :named assumption_FStar.UInt128.uint128__uu___haseq))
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 239 (Term_constr_id (FStar.UInt128.Mkuint128 @x0 @x1)))
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid constructor_distinct_FStar.UInt128.Mkuint128))
  :named constructor_distinct_FStar.UInt128.Mkuint128))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (= 233 (Term_constr_id FStar.UInt128.uint128)) :named constructor_distinct_FStar.UInt128.uint128))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt64.t @u0)))
    :pattern ((FStar.UInt64.t @u0))
    :qid constructor_distinct_FStar.UInt64.t))
  :named constructor_distinct_FStar.UInt64.t))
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
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_elim_FStar.UInt128.Mkuint128))
  :named data_elim_FStar.UInt128.Mkuint128))
; data constructor typing intro
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      (HasTypeFuel @u0 @x2 (FStar.UInt64.t Dummy_value)))
     (HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :pattern ((HasTypeFuel @u0 (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid data_typing_intro_FStar.UInt128.Mkuint128@tok))
  :named data_typing_intro_FStar.UInt128.Mkuint128@tok))
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
; Equation for FStar.BitVector.shift_left_vec
;;; Fact-ids: Name FStar.BitVector.shift_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(132,4-132,18); use=FStar.BitVector.fsti(132,4-132,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.shift_left_vec @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_GreaterThanOrEqual @x2 @x0)))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.BitVector.zero_vec @x0)
       (let ((@lb4 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
        (ite
         (= @lb4 (BoxBool true))
         @x1
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.Seq.Base.slice U_zero Prims.bool @x1 @x2 @x0)
          (FStar.BitVector.zero_vec @x2)))))))
    :pattern ((FStar.BitVector.shift_left_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.shift_left_vec))
  :named equation_FStar.BitVector.shift_left_vec))
; Equation for FStar.BitVector.shift_right_vec
;;; Fact-ids: Name FStar.BitVector.shift_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(146,4-146,19); use=FStar.BitVector.fsti(146,4-146,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.shift_right_vec @x0 @x1 @x2)
     (let ((@lb3 (Prims.op_GreaterThanOrEqual @x2 @x0)))
      (ite
       (= @lb3 (BoxBool true))
       (FStar.BitVector.zero_vec @x0)
       (let ((@lb4 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
        (ite
         (= @lb4 (BoxBool true))
         @x1
         (FStar.Seq.Base.append
          U_zero
          Prims.bool
          (FStar.BitVector.zero_vec @x2)
          (FStar.Seq.Base.slice U_zero Prims.bool @x1 (BoxInt 0) (Prims.op_Subtraction @x0 @x2))))))))
    :pattern ((FStar.BitVector.shift_right_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.shift_right_vec))
  :named equation_FStar.BitVector.shift_right_vec))
; Equation for FStar.BitVector.zero_vec
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.BitVector.zero_vec @x0)
     (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool false)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid equation_FStar.BitVector.zero_vec))
  :named equation_FStar.BitVector.zero_vec))
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.shift_left
;;; Fact-ids: Name FStar.UInt.shift_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(448,4-448,14); use=FStar.UInt.fsti(448,4-448,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.shift_left @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.shift_left_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid equation_FStar.UInt.shift_left))
  :named equation_FStar.UInt.shift_left))
; Equation for FStar.UInt.shift_right
;;; Fact-ids: Name FStar.UInt.shift_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(451,4-451,15); use=FStar.UInt.fsti(451,4-451,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.shift_right @x0 @x1 @x2)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.shift_right_vec @x0 (FStar.UInt.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid equation_FStar.UInt.shift_right))
  :named equation_FStar.UInt.shift_right))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; Equation for FStar.UInt.zero
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.zero @x0) (BoxInt 0))
    :pattern ((FStar.UInt.zero @x0))
    :qid equation_FStar.UInt.zero))
  :named equation_FStar.UInt.zero))
; Equation for FStar.UInt128.n
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
     (FStar.UInt128.n @u0)
     (BoxInt 128))
    :pattern
     (;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
      (FStar.UInt128.n @u0))
    :qid equation_FStar.UInt128.n))
  :named equation_FStar.UInt128.n))
; Equation for FStar.UInt128.t
;;; Fact-ids: Name FStar.UInt128.t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
     (FStar.UInt128.t @u0)
     FStar.UInt128.uint128)
    :pattern
     (;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
      (FStar.UInt128.t @u0))
    :qid equation_FStar.UInt128.t))
  :named equation_FStar.UInt128.t))
; Equation for FStar.UInt128.u32_64
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
     (FStar.UInt128.u32_64 @u0)
     (FStar.UInt32.uint_to_t (BoxInt 64)))
    :pattern
     (;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
      (FStar.UInt128.u32_64 @u0))
    :qid equation_FStar.UInt128.u32_64))
  :named equation_FStar.UInt128.u32_64))
; Equation for FStar.UInt128.uu___0
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (= FStar.UInt128.uu___0 Tm_unit) :named equation_FStar.UInt128.uu___0))
; Equation for FStar.UInt128.uu___1
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (= FStar.UInt128.uu___1 Tm_unit) :named equation_FStar.UInt128.uu___1))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for fuel-instrumented recursive function: FStar.UInt.from_vec
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (BoxInt 0)
        (Prims.op_Addition
         (Prims.op_Star
          (BoxInt 2)
          (FStar.UInt.from_vec.fuel_instrumented
           @u0
           (Prims.op_Subtraction @x1 (BoxInt 1))
           (FStar.Seq.Base.slice
            U_zero
            Prims.bool
            @x2
            (BoxInt 0)
            (Prims.op_Subtraction @x1 (BoxInt 1)))))
         (let
           ((@lb4 (FStar.Seq.Base.index U_zero Prims.bool @x2 (Prims.op_Subtraction @x1 (BoxInt 1)))))
          (ite (= @lb4 (BoxBool true)) (BoxInt 1) (BoxInt 0))))))))
    :weight 0
    :pattern ((FStar.UInt.from_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.from_vec.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.UInt.to_vec
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (=
      (FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 0))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.empty U_zero Prims.bool)
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (Prims.op_Division @x2 (BoxInt 2)))
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Equality Prims.int (Prims.op_Modulus @x2 (BoxInt 2)) (BoxInt 1))))))))
    :weight 0
    :pattern ((FStar.UInt.to_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.UInt.to_vec.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
; inversion axiom
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.UInt128.uint128) (is-FStar.UInt128.Mkuint128 @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.UInt128.uint128))
    :qid fuel_guarded_inversion_FStar.UInt128.uint128))
  :named fuel_guarded_inversion_FStar.UInt128.uint128))
; function token typing
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___0
   (Prims.squash (FStar.Pervasives.ambient U_zero Prims.int (FStar.UInt128.n Dummy_value))))
  :named function_token_typing_FStar.UInt128.uu___0))
; function token typing
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___1
   (Prims.squash
    (FStar.Pervasives.ambient
     (U_succ U_zero)
     Tm_refine_9d6af3f3535473623f7aec2f0501897f
     (FStar.UInt128.t Dummy_value))))
  :named function_token_typing_FStar.UInt128.uu___1))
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
; haseq for Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1))))
    :qid haseqTm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named haseqTm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
; haseq for Tm_refine_0ea1fba779ad5718e28476faeef94d56
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0))))
    :qid haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
; haseq for Tm_refine_150c87740acaa31f788a9e84dd5820c2
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Seq.Base.seq U_zero Prims.bool))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))))
    :qid haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named haseqTm_refine_150c87740acaa31f788a9e84dd5820c2))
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
; haseq for Tm_refine_34425c23b534b8a294f8f063dd9faa4b
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1))))
    :qid haseqTm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named haseqTm_refine_34425c23b534b8a294f8f063dd9faa4b))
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
; haseq for Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0))))
    :qid haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
; haseq for Tm_refine_6ccf0869e6825997ab860bb25791c11f
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1))))
    :qid haseqTm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named haseqTm_refine_6ccf0869e6825997ab860bb25791c11f))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0))))
    :qid haseqTm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named haseqTm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_aa4b3d268075d84252df525db1f85524
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1))))
    :qid haseqTm_refine_aa4b3d268075d84252df525db1f85524))
  :named haseqTm_refine_aa4b3d268075d84252df525db1f85524))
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
; haseq for Tm_refine_bc552b2c624e2add758b3ac761c0c563
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1))))
    :qid haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
; haseq for Tm_refine_c0ec47abc53a2509e744dad22ccf8191
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1))))
    :qid haseqTm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named haseqTm_refine_c0ec47abc53a2509e744dad22ccf8191))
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
; haseq for Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d
;;; Fact-ids: Name FStar.UInt128.add_u64_shift_left; Namespace FStar.UInt128
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
   (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
  :named haseqTm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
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
; haseq for Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
   (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
  :named haseqTm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
; haseq for Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1))))
    :qid haseqTm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named haseqTm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; haseq for Tm_refine_ebf0af240d826e12ec6c1570ad81631c
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1))))
    :qid haseqTm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named haseqTm_refine_ebf0af240d826e12ec6c1570ad81631c))
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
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
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! (HasType FStar.UInt128.uint128 (Tm_type U_zero)) :named kinding_FStar.UInt128.uint128@tok))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Lemma: FStar.BitVector.shift_left_vec_lemma_1
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x2)))
     ;; def=FStar.BitVector.fsti(137,21-137,60); use=FStar.BitVector.fsti(137,21-137,60)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3)
      (BoxBool false)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_left_vec_lemma_1))
  :named lemma_FStar.BitVector.shift_left_vec_lemma_1))
; Lemma: FStar.BitVector.shift_left_vec_lemma_2
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x2)))
     ;; def=FStar.BitVector.fsti(142,21-142,70); use=FStar.BitVector.fsti(142,21-142,70)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Addition @x3 @x2))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_left_vec_lemma_2))
  :named lemma_FStar.BitVector.shift_left_vec_lemma_2))
; Lemma: FStar.BitVector.shift_right_vec_lemma_1
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x2)))
     ;; def=FStar.BitVector.fsti(151,21-151,61); use=FStar.BitVector.fsti(151,21-151,61)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3)
      (BoxBool false)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_right_vec_lemma_1))
  :named lemma_FStar.BitVector.shift_right_vec_lemma_1))
; Lemma: FStar.BitVector.shift_right_vec_lemma_2
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x2)))
     ;; def=FStar.BitVector.fsti(156,21-156,71); use=FStar.BitVector.fsti(156,21-156,71)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Subtraction @x3 @x2))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.shift_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.shift_right_vec_lemma_2))
  :named lemma_FStar.BitVector.shift_right_vec_lemma_2))
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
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
; Lemma: FStar.UInt.index_to_vec_ones
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(432,17-434,68); use=FStar.UInt.fsti(432,17-434,68)
     (and
      ;; def=FStar.UInt.fsti(432,18-432,34); use=FStar.UInt.fsti(432,18-432,34)
      (<=
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel @x1))
       (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel @x0)))
      ;; def=FStar.UInt.fsti(433,10-433,67); use=FStar.UInt.fsti(433,10-433,67)
      (implies
       ;; def=FStar.UInt.fsti(433,11-433,20); use=FStar.UInt.fsti(433,11-433,20)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (Prims.op_Subtraction @x0 @x1)))
       ;; def=FStar.UInt.fsti(433,25-433,66); use=FStar.UInt.fsti(433,25-433,66)
       (=
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          ZFuel
          @x0
          (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
         @x2)
        (BoxBool false)))
      ;; def=FStar.UInt.fsti(434,10-434,67); use=FStar.UInt.fsti(434,10-434,67)
      (implies
       ;; def=FStar.UInt.fsti(434,11-434,21); use=FStar.UInt.fsti(434,11-434,21)
       (<= (BoxInt_proj_0 (Prims.op_Subtraction @x0 @x1)) (BoxInt_proj_0 @x2))
       ;; def=FStar.UInt.fsti(434,26-434,66); use=FStar.UInt.fsti(434,26-434,66)
       (=
        (FStar.Seq.Base.index
         U_zero
         Prims.bool
         (FStar.UInt.to_vec.fuel_instrumented
          ZFuel
          @x0
          (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
         @x2)
        (BoxBool true)))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (Prims.op_Subtraction (Prims.pow2.fuel_instrumented ZFuel @x1) (BoxInt 1)))
       @x2))
    :qid lemma_FStar.UInt.index_to_vec_ones))
  :named lemma_FStar.UInt.index_to_vec_ones))
; Lemma: FStar.UInt.inverse_aux
;;; Fact-ids: Name FStar.UInt.inverse_aux; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(196,33-196,78); use=FStar.UInt.fsti(196,33-196,78)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1))
       @x2))
    :qid lemma_FStar.UInt.inverse_aux))
  :named lemma_FStar.UInt.inverse_aux))
; Lemma: FStar.UInt.inverse_num_lemma
;;; Fact-ids: Name FStar.UInt.inverse_num_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     ;; def=FStar.UInt.fsti(204,33-204,60); use=FStar.UInt.fsti(204,33-204,60)
     (=
      @x1
      (FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1))))
    :pattern
     ((FStar.UInt.from_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_num_lemma))
  :named lemma_FStar.UInt.inverse_num_lemma))
; Lemma: FStar.UInt.inverse_vec_lemma
;;; Fact-ids: Name FStar.UInt.inverse_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fsti(200,33-200,66)
     (Valid
      ;; def=FStar.UInt.fsti(200,33-200,66); use=FStar.UInt.fsti(200,33-200,66)
      (FStar.Seq.Base.equal
       U_zero
       Prims.bool
       @x1
       (FStar.UInt.to_vec.fuel_instrumented
        ZFuel
        @x0
        (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))))
    :pattern
     ((FStar.UInt.to_vec.fuel_instrumented
       ZFuel
       @x0
       (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 @x1)))
    :qid lemma_FStar.UInt.inverse_vec_lemma))
  :named lemma_FStar.UInt.inverse_vec_lemma))
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fsti(35,12-35,49)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
; Lemma: FStar.UInt.shift_left_value_lemma
;;; Fact-ids: Name FStar.UInt.shift_left_value_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     ;; def=FStar.UInt.fsti(553,17-553,58); use=FStar.UInt.fsti(553,17-553,58)
     (=
      (FStar.UInt.shift_left @x0 @x1 @x2)
      (Prims.op_Modulus
       (Prims.op_Star @x1 (Prims.pow2.fuel_instrumented ZFuel @x2))
       (Prims.pow2.fuel_instrumented ZFuel @x0))))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid lemma_FStar.UInt.shift_left_value_lemma))
  :named lemma_FStar.UInt.shift_left_value_lemma))
; Lemma: FStar.UInt.shift_right_value_lemma
;;; Fact-ids: Name FStar.UInt.shift_right_value_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     ;; def=FStar.UInt.fsti(570,17-570,48); use=FStar.UInt.fsti(570,17-570,48)
     (=
      (FStar.UInt.shift_right @x0 @x1 @x2)
      (Prims.op_Division @x1 (Prims.pow2.fuel_instrumented ZFuel @x2))))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid lemma_FStar.UInt.shift_right_value_lemma))
  :named lemma_FStar.UInt.shift_right_value_lemma))
; Lemma: FStar.UInt.zero_from_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_from_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.UInt.fsti(242,33-242,64); use=FStar.UInt.fsti(242,33-242,64)
     (=
      (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0))
      (FStar.UInt.zero @x0)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.zero_vec @x0)))
    :qid lemma_FStar.UInt.zero_from_vec_lemma))
  :named lemma_FStar.UInt.zero_from_vec_lemma))
; Lemma: FStar.UInt.zero_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.zero_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(238,33-238,82); use=FStar.UInt.fsti(238,33-238,82)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.zero_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.zero @x0))
       @x1))
    :qid lemma_FStar.UInt.zero_to_vec_lemma))
  :named lemma_FStar.UInt.zero_to_vec_lemma))
; Lemma: FStar.UInt32.uv_inv
;;; Fact-ids: Name FStar.UInt32.uv_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     ;; def=FStar.UInt32.fsti(63,11-63,33); use=FStar.UInt32.fsti(63,11-63,33)
     (= (FStar.UInt32.uint_to_t (FStar.UInt32.v @x0)) @x0))
    :pattern ((FStar.UInt32.v @x0))
    :qid lemma_FStar.UInt32.uv_inv))
  :named lemma_FStar.UInt32.uv_inv))
; Lemma: FStar.UInt32.vu_inv
;;; Fact-ids: Name FStar.UInt32.vu_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     ;; def=FStar.UInt32.fsti(68,11-68,33); use=FStar.UInt32.fsti(68,11-68,33)
     (= (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid lemma_FStar.UInt32.vu_inv))
  :named lemma_FStar.UInt32.vu_inv))
; Lemma: FStar.UInt64.uv_inv
;;; Fact-ids: Name FStar.UInt64.uv_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fsti(63,11-63,33)
     (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid lemma_FStar.UInt64.uv_inv))
  :named lemma_FStar.UInt64.uv_inv))
; Lemma: FStar.UInt64.vu_inv
;;; Fact-ids: Name FStar.UInt64.vu_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fsti(68,11-68,33)
     (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid lemma_FStar.UInt64.vu_inv))
  :named lemma_FStar.UInt64.vu_inv))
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
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Prims.op_GreaterThanOrEqual @x0 @x1)
     (BoxBool (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_GreaterThanOrEqual))
  :named primitive_Prims.op_GreaterThanOrEqual))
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
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@high (FStar.UInt128.Mkuint128 @x0 @x1)) @x1)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@high))
  :named projection_inverse_FStar.UInt128.Mkuint128_@high))
; Projection inverse
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.Mkuint128_@low (FStar.UInt128.Mkuint128 @x0 @x1)) @x0)
    :pattern ((FStar.UInt128.Mkuint128 @x0 @x1))
    :qid projection_inverse_FStar.UInt128.Mkuint128_@low))
  :named projection_inverse_FStar.UInt128.Mkuint128_@low))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(209,21-209,68); use=FStar.UInt64.fsti(209,21-209,68)
      (=
       (FStar.UInt.shift_right (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt32.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named refinement_interpretation_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.UInt32.fsti(59,21-59,28)
      (= (FStar.UInt32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2)))
    :qid refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq U_zero Prims.bool))
      ;; def=FStar.BitVector.fsti(31,36-31,50); use=FStar.BitVector.fsti(31,36-31,50)
      (= (FStar.Seq.Base.length U_zero Prims.bool @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x2)))
    :qid refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_interpretation_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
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
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named refinement_interpretation_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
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
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fsti(59,21-59,28)
      (= (FStar.UInt64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2)))
    :qid refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_GreaterThanOrEqual @x1 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named refinement_interpretation_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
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
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt.fsti(430,47-430,53); use=FStar.UInt.fsti(430,47-430,53)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x2)))
    :qid refinement_interpretation_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_interpretation_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.UInt32.fsti(117,21-117,36)
      (= (Prims.op_Subtraction (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_aa4b3d268075d84252df525db1f85524 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_interpretation_Tm_refine_aa4b3d268075d84252df525db1f85524))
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
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt64.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_GreaterThanOrEqual @x1 @x3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named refinement_interpretation_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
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
;;; Fact-ids: Name FStar.UInt128.add_u64_shift_left; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(551,38-551,62); use=FStar.UInt128.fst(551,38-551,62)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt128.fst(551,48-551,60); use=FStar.UInt128.fst(551,48-551,60)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
    :qid refinement_interpretation_Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
  :named refinement_interpretation_Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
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
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(527,20-527,42); use=FStar.UInt128.fst(527,20-527,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt128.fst(527,28-527,41); use=FStar.UInt128.fst(527,28-527,41)
      (= (FStar.UInt32.v @x1) (BoxInt 64))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
    :qid refinement_interpretation_Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
  :named refinement_interpretation_Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
; refinement_interpretation
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x1 @x2))
      (BoxBool_proj_0 (Prims.op_LessThan @x1 (Prims.op_Subtraction @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_interpretation_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(214,21-214,67); use=FStar.UInt64.fsti(214,21-214,67)
      (=
       (FStar.UInt.shift_left (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt32.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named refinement_interpretation_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,42-207,43); use=FStar.UInt64.fsti(207,42-207,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
  :named refinement_kinding_Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,21-31,51); use=FStar.BitVector.fsti(31,21-31,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
  :named refinement_kinding_Tm_refine_150c87740acaa31f788a9e84dd5820c2))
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
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(150,59-150,83); use=FStar.BitVector.fsti(150,59-150,83)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
  :named refinement_kinding_Tm_refine_34425c23b534b8a294f8f063dd9faa4b))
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
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(136,58-136,87); use=FStar.BitVector.fsti(136,58-136,87)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6ccf0869e6825997ab860bb25791c11f @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
  :named refinement_kinding_Tm_refine_6ccf0869e6825997ab860bb25791c11f))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,27-115,28); use=FStar.UInt32.fsti(115,27-115,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
  :named refinement_kinding_Tm_refine_aa4b3d268075d84252df525db1f85524))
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
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(155,59-155,84); use=FStar.BitVector.fsti(155,59-155,84)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
  :named refinement_kinding_Tm_refine_c0ec47abc53a2509e744dad22ccf8191))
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
;;; Fact-ids: Name FStar.UInt128.add_u64_shift_left; Namespace FStar.UInt128
(assert
 (! (HasType Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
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
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! (HasType Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,41-212,42); use=FStar.UInt64.fsti(212,41-212,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
  :named refinement_kinding_Tm_refine_ebf0af240d826e12ec6c1570ad81631c))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; subterm ordering
;;; Fact-ids: Name FStar.UInt128.uint128; Namespace FStar.UInt128; Name FStar.UInt128.Mkuint128; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(114,5-114,12); use=FStar.UInt128.fst(114,5-114,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.UInt128.Mkuint128 @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (FStar.UInt128.Mkuint128 @x1 @x2)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.UInt128.Mkuint128 @x1 @x2) FStar.UInt128.uint128))
    :qid subterm_ordering_FStar.UInt128.Mkuint128))
  :named subterm_ordering_FStar.UInt128.Mkuint128))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2) (FStar.UInt.uint_t @x1)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.from_vec.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.nat) (HasType @x2 (FStar.UInt.uint_t @x1)))
     (HasType (FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.UInt.to_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
  :named token_correspondence_FStar.UInt.to_vec.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.BitVector.bv_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid typing_FStar.BitVector.bv_t))
  :named typing_FStar.BitVector.bv_t))
; free var typing
;;; Fact-ids: Name FStar.BitVector.shift_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(132,4-132,18); use=FStar.BitVector.fsti(132,4-132,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.shift_left_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.shift_left_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.shift_left_vec))
  :named typing_FStar.BitVector.shift_left_vec))
; free var typing
;;; Fact-ids: Name FStar.BitVector.shift_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(146,4-146,19); use=FStar.BitVector.fsti(146,4-146,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.shift_right_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.shift_right_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.shift_right_vec))
  :named typing_FStar.BitVector.shift_right_vec))
; free var typing
;;; Fact-ids: Name FStar.BitVector.zero_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(36,4-36,12); use=FStar.BitVector.fsti(36,4-36,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     (HasType (FStar.BitVector.zero_vec @x0) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.zero_vec @x0))
    :qid typing_FStar.BitVector.zero_vec))
  :named typing_FStar.BitVector.zero_vec))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.ambient; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(144,4-144,11); use=FStar.Pervasives.fsti(144,4-144,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Pervasives.ambient @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Pervasives.ambient @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.ambient))
  :named typing_FStar.Pervasives.ambient))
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
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.from_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(185,8-185,16); use=FStar.UInt.fsti(185,8-185,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.UInt.from_vec @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.from_vec @x0 @x1))
    :qid typing_FStar.UInt.from_vec))
  :named typing_FStar.UInt.from_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.shift_left; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(448,4-448,14); use=FStar.UInt.fsti(448,4-448,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.shift_left @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.shift_left @x0 @x1 @x2))
    :qid typing_FStar.UInt.shift_left))
  :named typing_FStar.UInt.shift_left))
; free var typing
;;; Fact-ids: Name FStar.UInt.shift_right; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(451,4-451,15); use=FStar.UInt.fsti(451,4-451,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.UInt.shift_right @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.shift_right @x0 @x1 @x2))
    :qid typing_FStar.UInt.shift_right))
  :named typing_FStar.UInt.shift_right))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name FStar.UInt.to_vec; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(181,8-181,14); use=FStar.UInt.fsti(181,8-181,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.to_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.UInt.to_vec @x0 @x1))
    :qid typing_FStar.UInt.to_vec))
  :named typing_FStar.UInt.to_vec))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.zero @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.zero @x0))
    :qid typing_FStar.UInt.zero))
  :named typing_FStar.UInt.zero))
; free var typing
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.n @u0) Prims.int)
    :pattern ((FStar.UInt128.n @u0))
    :qid typing_FStar.UInt128.n))
  :named typing_FStar.UInt128.n))
; free var typing
;;; Fact-ids: Name FStar.UInt128.t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(116,4-116,5); use=FStar.UInt128.fst(116,4-116,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.t @u0) Tm_refine_9d6af3f3535473623f7aec2f0501897f)
    :pattern ((FStar.UInt128.t @u0))
    :qid typing_FStar.UInt128.t))
  :named typing_FStar.UInt128.t))
; free var typing
;;; Fact-ids: Name FStar.UInt128.u32_64; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fst(527,12-527,18); use=FStar.UInt128.fst(527,12-527,18)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.u32_64 @u0) Tm_refine_e1d24c158e7f5ef1f6415367ebc96e66)
    :pattern ((FStar.UInt128.u32_64 @u0))
    :qid typing_FStar.UInt128.u32_64))
  :named typing_FStar.UInt128.u32_64))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uu___0; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___0
   (Prims.squash (FStar.Pervasives.ambient U_zero Prims.int (FStar.UInt128.n Dummy_value))))
  :named typing_FStar.UInt128.uu___0))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uu___1; Namespace FStar.UInt128
(assert
 (! (HasType
   FStar.UInt128.uu___1
   (Prims.squash
    (FStar.Pervasives.ambient
     (U_succ U_zero)
     Tm_refine_9d6af3f3535473623f7aec2f0501897f
     (FStar.UInt128.t Dummy_value))))
  :named typing_FStar.UInt128.uu___1))
; free var typing
;;; Fact-ids: Name FStar.UInt32.sub; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(115,4-115,7); use=FStar.UInt32.fsti(115,4-115,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
      (Valid
       ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt32.fsti(116,12-116,32)
       (FStar.UInt.size (Prims.op_Subtraction (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.sub @x0 @x1) (Tm_refine_aa4b3d268075d84252df525db1f85524 @x0 @x1)))
    :pattern ((FStar.UInt32.sub @x0 @x1))
    :qid typing_FStar.UInt32.sub))
  :named typing_FStar.UInt32.sub))
; free var typing
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     (HasType (FStar.UInt32.uint_to_t @x0) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid typing_FStar.UInt32.uint_to_t))
  :named typing_FStar.UInt32.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.v; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(51,4-51,5); use=FStar.UInt32.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     (HasType (FStar.UInt32.v @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt32.v @x0))
    :qid typing_FStar.UInt32.v))
  :named typing_FStar.UInt32.v))
; free var typing
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,4-87,7); use=FStar.UInt64.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.add @x0 @x1) (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
    :pattern ((FStar.UInt64.add @x0 @x1))
    :qid typing_FStar.UInt64.add))
  :named typing_FStar.UInt64.add))
; free var typing
;;; Fact-ids: Name FStar.UInt64.shift_left; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(212,4-212,14); use=FStar.UInt64.fsti(212,4-212,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(213,12-213,28); use=FStar.UInt64.fsti(213,12-213,28)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt64.shift_left @x0 @x1) (Tm_refine_ebf0af240d826e12ec6c1570ad81631c @x0 @x1)))
    :pattern ((FStar.UInt64.shift_left @x0 @x1))
    :qid typing_FStar.UInt64.shift_left))
  :named typing_FStar.UInt64.shift_left))
; free var typing
;;; Fact-ids: Name FStar.UInt64.shift_right; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(207,4-207,15); use=FStar.UInt64.fsti(207,4-207,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(208,12-208,28); use=FStar.UInt64.fsti(208,12-208,28)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType
      (FStar.UInt64.shift_right @x0 @x1)
      (Tm_refine_0556f625b89f1ac99fd21e82e26fe9e0 @x0 @x1)))
    :pattern ((FStar.UInt64.shift_right @x0 @x1))
    :qid typing_FStar.UInt64.shift_right))
  :named typing_FStar.UInt64.shift_right))
; free var typing
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt64.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt64.t @u0))
    :qid typing_FStar.UInt64.t))
  :named typing_FStar.UInt64.t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt64.uint_to_t @x0) (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid typing_FStar.UInt64.uint_to_t))
  :named typing_FStar.UInt64.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(51,4-51,5); use=FStar.UInt64.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt64.v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.v @x0))
    :qid typing_FStar.UInt64.v))
  :named typing_FStar.UInt64.v))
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
;;; Fact-ids: Name Prims.op_GreaterThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(544,4-544,25); use=Prims.fst(544,4-544,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThanOrEqual @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThanOrEqual @x0 @x1))
    :qid typing_Prims.op_GreaterThanOrEqual))
  :named typing_Prims.op_GreaterThanOrEqual))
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
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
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

(declare-fun Tm_refine_736a36f126e55a156e87d8a169910ef0 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt128.fst(729,73-741,18)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_736a36f126e55a156e87d8a169910ef0))
  :named refinement_kinding_Tm_refine_736a36f126e55a156e87d8a169910ef0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt128.fst(729,73-741,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt128.fst(727,12-727,26); use=FStar.UInt128.fst(729,73-741,18)
      (not (= (FStar.UInt32.v @x2) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x2)))
    :qid refinement_interpretation_Tm_refine_736a36f126e55a156e87d8a169910ef0))
  :named refinement_interpretation_Tm_refine_736a36f126e55a156e87d8a169910ef0))
; haseq for Tm_refine_736a36f126e55a156e87d8a169910ef0
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.UInt128.fst(729,73-741,18)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x0))))
    :qid haseqTm_refine_736a36f126e55a156e87d8a169910ef0))
  :named haseqTm_refine_736a36f126e55a156e87d8a169910ef0))
; Encoding query formula : forall (hi: FStar.UInt64.t) (lo: FStar.UInt64.t) (s: FStar.UInt32.t{FStar.UInt32.v s < 64}).
;   (forall (r: _: FStar.UInt64.t{FStar.UInt32.v s <> 0}).
;       (* - Could not prove post-condition *)
;       (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;       (forall (return_val: Prims.nat).
;           return_val == FStar.UInt32.v s ==>
;           (forall (any_result: Prims.pos).
;               Prims.pow2 (FStar.UInt32.v s) == any_result ==>
;               (Prims.pow2 (FStar.UInt32.v s) > 0 ==> Prims.pow2 (FStar.UInt32.v s) <> 0) /\
;               (forall (return_val: Prims.nonzero).
;                   return_val == Prims.pow2 (FStar.UInt32.v s) ==>
;                   Prims.pow2 (FStar.UInt32.v s) == return_val ==>
;                   (forall (any_result: Prims.int).
;                       FStar.UInt64.v lo / Prims.pow2 (FStar.UInt32.v s) == any_result ==>
;                       64 - FStar.UInt32.v s >= 0 /\
;                       (forall (return_val: Prims.nat).
;                           return_val == 64 - FStar.UInt32.v s ==>
;                           (forall (any_result: Prims.pos).
;                               Prims.pow2 (64 - FStar.UInt32.v s) == any_result ==>
;                               (forall (return_val: Prims.pos).
;                                   return_val == Prims.pow2 (64 - FStar.UInt32.v s) ==>
;                                   Prims.pow2 (64 - FStar.UInt32.v s) == return_val ==>
;                                   (forall (any_result: Prims.int).
;                                       FStar.UInt64.v hi * Prims.pow2 (64 - FStar.UInt32.v s) ==
;                                       any_result ==>
;                                       Prims.pow2 64 > 0 ==> Prims.pow2 64 <> 0))))))))) /\
;   (forall (p: Prims.pure_post FStar.UInt64.t).
;       FStar.UInt32.v s <> 0 /\
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt64.v pure_result ==
;           FStar.UInt64.v lo / Prims.pow2 (FStar.UInt32.v s) +
;           FStar.UInt64.v hi * Prims.pow2 (64 - FStar.UInt32.v s) % Prims.pow2 64 ==>
;           p pure_result) ==>
;       FStar.UInt32.v s < 64 /\
;       (forall (pure_result: FStar.UInt64.t).
;           FStar.UInt.shift_right (FStar.UInt64.v lo) (FStar.UInt32.v s) = FStar.UInt64.v pure_result ==>
;           FStar.UInt64.shift_right lo s == pure_result ==>
;           FStar.UInt.size (FStar.UInt32.v FStar.UInt128.u32_64 - FStar.UInt32.v s) 32 /\
;           (forall (pure_result: FStar.UInt32.t).
;               FStar.UInt32.v FStar.UInt128.u32_64 - FStar.UInt32.v s = FStar.UInt32.v pure_result ==>
;               FStar.UInt32.sub FStar.UInt128.u32_64 s == pure_result ==>
;               FStar.UInt32.v (FStar.UInt32.sub FStar.UInt128.u32_64 s) < 64 /\
;               (forall (pure_result: FStar.UInt64.t).
;                   FStar.UInt.shift_left (FStar.UInt64.v hi)
;                     (FStar.UInt32.v (FStar.UInt32.sub FStar.UInt128.u32_64 s)) =
;                   FStar.UInt64.v pure_result ==>
;                   FStar.UInt64.shift_left hi (FStar.UInt32.sub FStar.UInt128.u32_64 s) ==
;                   pure_result ==>
;                   (forall (b: FStar.UInt.uint_t 32).
;                       FStar.UInt32.v s == b ==>
;                       (FStar.UInt.size b 32 ==> b >= 0) /\
;                       (forall (any_result: FStar.UInt.uint_t 32).
;                           b == any_result ==>
;                           (forall (any_result: Prims.pos).
;                               Prims.pow2 b == any_result ==>
;                               (Prims.pow2 b > 0 ==> Prims.pow2 b <> 0) /\
;                               (forall (return_val: Prims.nonzero).
;                                   return_val == Prims.pow2 b ==>
;                                   Prims.pow2 b == return_val ==>
;                                   (forall (any_result: Prims.int).
;                                       FStar.UInt64.v lo / Prims.pow2 b == any_result ==>
;                                       (FStar.UInt.size b 32 ==> b >= 0) /\
;                                       (forall (any_result: FStar.UInt.uint_t 32).
;                                           b == any_result ==>
;                                           (forall (any_result: Prims.pos).
;                                               Prims.pow2 b == any_result ==>
;                                               (Prims.pow2 b > 0 ==> Prims.pow2 b <> 0) /\
;                                               (forall (return_val: Prims.nonzero).
;                                                   return_val == Prims.pow2 b ==>
;                                                   Prims.pow2 b == return_val ==>
;                                                   (forall (any_result: Prims.int).
;                                                       FStar.UInt64.v hi % Prims.pow2 b == any_result ==>
;                                                       64 - b >= 0 /\
;                                                       (forall (return_val: Prims.nat).
;                                                           return_val == 64 - b ==>
;                                                           (forall (any_result: Prims.pos).
;                                                               Prims.pow2 (64 - b) == any_result ==>
;                                                               (forall (return_val: Prims.pos).
;                                                                   return_val == Prims.pow2 (64 - b) ==>
;                                                                   Prims.pow2 (64 - b) == return_val ==>
;                                                                   (forall (any_result: Prims.int).
;                                                                       FStar.UInt64.v hi %
;                                                                       Prims.pow2 b *
;                                                                       Prims.pow2 (64 - b) ==
;                                                                       any_result ==>
;                                                                       64 - b >= 0 /\
;                                                                       (forall (return_val:
;                                                                           Prims.nat).
;                                                                           return_val == 64 - b ==>
;                                                                           (FStar.UInt.size b 32 ==>
;                                                                             b >= 0) /\
;                                                                           (forall (any_result:
;                                                                               FStar.UInt.uint_t 32).
;                                                                               b == any_result ==>
;                                                                               (forall (pure_result:
;                                                                                   Prims.unit).
;                                                                                   Prims.pow2 (64 - b
;                                                                                     ) *
;                                                                                   Prims.pow2 b =
;                                                                                   Prims.pow2 (64 - b +
;                                                                                       b) ==>
;                                                                                   (FStar.UInt.size (FStar.UInt64.v
;                                                                                           hi)
;                                                                                       64 ==>
;                                                                                     FStar.UInt64.v hi
;                                                                                      >=
;                                                                                     0) /\
;                                                                                   (forall (return_val:
;                                                                                       Prims.nat).
;                                                                                       return_val ==
;                                                                                       FStar.UInt64.v
;                                                                                         hi ==>
;                                                                                       64 - b >= 0 /\
;                                                                                       (forall (return_val:
;                                                                                           Prims.nat)
;                                                                                         .
;                                                                                           return_val ==
;                                                                                           64 - b ==>
;                                                                                           (forall (any_result:
;                                                                                               Prims.pos)
;                                                                                             .
;                                                                                               Prims.pow2
;                                                                                                 (64 -
;                                                                                                   b) ==
;                                                                                               any_result ==>
;                                                                                               (FStar.UInt.size
;                                                                                                   b
;                                                                                                   32 ==>
;                                                                                                 b >=
;                                                                                                 0) /\
;                                                                                               (forall
;                                                                                                   (any_result:
;                                                                                                   FStar.UInt.uint_t
;                                                                                                     32
;                                                                                                   ).
;                                                                                                   b ==
;                                                                                                   any_result ==>
;                                                                                                   (forall
;                                                                                                       (any_result:
;                                                                                                       Prims.pos)
;                                                                                                     .
;                                                                                                       Prims.pow2
;                                                                                                         b
;                                                                                                        ==
;                                                                                                       any_result ==>
;                                                                                                       (
;                                                                                                         forall
;                                                                                                           (pure_result:
;                                                                                                           Prims.unit)
;                                                                                                         .
;                                                                                                           FStar.UInt64.v
;                                                                                                             hi
;                                                                                                            %
;                                                                                                           Prims.pow2
;                                                                                                             b
;                                                                                                            *
;                                                                                                           Prims.pow2
;                                                                                                             (
;                                                                                                               64 -
;                                                                                                               b
;                                                                                                             )
;                                                                                                            ==
;                                                                                                           FStar.UInt64.v
;                                                                                                             hi
;                                                                                                            *
;                                                                                                           Prims.pow2
;                                                                                                             (
;                                                                                                               64 -
;                                                                                                               b
;                                                                                                             )
;                                                                                                            %
;                                                                                                           (Prims.pow2
;                                                                                                             (
;                                                                                                               64 -
;                                                                                                               b
;                                                                                                             )
;                                                                                                            *
;                                                                                                           Prims.pow2
;                                                                                                             b
;                                                                                                           ) ==>
;                                                                                                           FStar.UInt64.v
;                                                                                                             pure_result
;                                                                                                            ==
;                                                                                                           any_result /\
;                                                                                                           (
;                                                                                                             forall
;                                                                                                               (pure_result:
;                                                                                                               Prims.unit)
;                                                                                                             .
;                                                                                                               FStar.UInt64.v
;                                                                                                                 pure_result
;                                                                                                                ==
;                                                                                                               any_result ==>
;                                                                                                               (
;                                                                                                                 FStar.UInt.size
;                                                                                                                   b
;                                                                                                                   32
;                                                                                                                  ==>
;                                                                                                                 b >=
;                                                                                                                 0 /\
;                                                                                                                 b <=
;                                                                                                                 64
;                                                                                                               ) /\
;                                                                                                               (
;                                                                                                                 forall
;                                                                                                                   (any_result:
;                                                                                                                   FStar.UInt.uint_t
;                                                                                                                     32
;                                                                                                                   )
;                                                                                                                 .
;                                                                                                                   b ==
;                                                                                                                   any_result ==>
;                                                                                                                   (
;                                                                                                                     forall
;                                                                                                                       (pure_result:
;                                                                                                                       Prims.unit)
;                                                                                                                     .
;                                                                                                                       FStar.UInt64.v
;                                                                                                                         lo
;                                                                                                                        /
;                                                                                                                       Prims.pow2
;                                                                                                                         b
;                                                                                                                        <
;                                                                                                                       Prims.pow2
;                                                                                                                         (
;                                                                                                                           64 -
;                                                                                                                           b
;                                                                                                                         )
;                                                                                                                        ==>
;                                                                                                                       64 -
;                                                                                                                       b >=
;                                                                                                                       0 /\
;                                                                                                                       (
;                                                                                                                         forall
;                                                                                                                           (return_val:
;                                                                                                                           Prims.nat)
;                                                                                                                         .
;                                                                                                                           return_val ==
;                                                                                                                           64 -
;                                                                                                                           b ==>
;                                                                                                                           (
;                                                                                                                             forall
;                                                                                                                               (any_result:
;                                                                                                                               Prims.pos)
;                                                                                                                             .
;                                                                                                                               Prims.pow2
;                                                                                                                                 (
;                                                                                                                                   64 -
;                                                                                                                                   b
;                                                                                                                                 )
;                                                                                                                                ==
;                                                                                                                               any_result ==>
;                                                                                                                               (
;                                                                                                                                 forall
;                                                                                                                                   (return_val:
;                                                                                                                                   Prims.pos)
;                                                                                                                                 .
;                                                                                                                                   return_val ==
;                                                                                                                                   Prims.pow2
;                                                                                                                                     (
;                                                                                                                                       64 -
;                                                                                                                                       b
;                                                                                                                                     )
;                                                                                                                                    ==>
;                                                                                                                                   Prims.pow2
;                                                                                                                                     (
;                                                                                                                                       64 -
;                                                                                                                                       b
;                                                                                                                                     )
;                                                                                                                                    ==
;                                                                                                                                   return_val ==>
;                                                                                                                                   (
;                                                                                                                                     forall
;                                                                                                                                       (any_result:
;                                                                                                                                       Prims.bool)
;                                                                                                                                     .
;                                                                                                                                       any_result <
;                                                                                                                                       Prims.pow2
;                                                                                                                                         (
;                                                                                                                                           64 -
;                                                                                                                                           b
;                                                                                                                                         )
;                                                                                                                                        ==
;                                                                                                                                       any_result ==>
;                                                                                                                                       (
;                                                                                                                                         forall
;                                                                                                                                           (any_result:
;                                                                                                                                           Prims.prop)
;                                                                                                                                         .
;                                                                                                                                           any_result <
;                                                                                                                                           Prims.pow2
;                                                                                                                                             (
;                                                                                                                                               64 -
;                                                                                                                                               b
;                                                                                                                                             )
;                                                                                                                                            ==
;                                                                                                                                           any_result ==>
;                                                                                                                                           any_result <
;                                                                                                                                           Prims.pow2
;                                                                                                                                             (
;                                                                                                                                               64 -
;                                                                                                                                               b
;                                                                                                                                             )
;                                                                                                                                            /\
;                                                                                                                                           (
;                                                                                                                                             forall
;                                                                                                                                               (pure_result:
;                                                                                                                                               Prims.unit)
;                                                                                                                                             .
;                                                                                                                                               any_result <
;                                                                                                                                               Prims.pow2
;                                                                                                                                                 (
;                                                                                                                                                   64 -
;                                                                                                                                                   b
;                                                                                                                                                 )
;                                                                                                                                                ==>
;                                                                                                                                               (
;                                                                                                                                                 FStar.UInt.size
;                                                                                                                                                   (
;                                                                                                                                                     FStar.UInt64.v
;                                                                                                                                                       hi
; 
;                                                                                                                                                   )
;                                                                                                                                                   64
;                                                                                                                                                  ==>
;                                                                                                                                                 FStar.UInt64.v
;                                                                                                                                                   hi
;                                                                                                                                                  >=
;                                                                                                                                                 0
;                                                                                                                                               ) /\
;                                                                                                                                               (
;                                                                                                                                                 forall
;                                                                                                                                                   (return_val:
;                                                                                                                                                   Prims.nat)
;                                                                                                                                                 .
;                                                                                                                                                   return_val ==
;                                                                                                                                                   FStar.UInt64.v
;                                                                                                                                                     hi
;                                                                                                                                                    ==>
;                                                                                                                                                   (
;                                                                                                                                                     FStar.UInt.size
;                                                                                                                                                       b
;                                                                                                                                                       32
;                                                                                                                                                      ==>
;                                                                                                                                                     b >=
;                                                                                                                                                     0
;                                                                                                                                                   ) /\
;                                                                                                                                                   (
;                                                                                                                                                     forall
;                                                                                                                                                       (any_result:
;                                                                                                                                                       FStar.UInt.uint_t
;                                                                                                                                                         32
;                                                                                                                                                       )
;                                                                                                                                                     .
;                                                                                                                                                       b ==
;                                                                                                                                                       any_result ==>
;                                                                                                                                                       64 -
;                                                                                                                                                       b >=
;                                                                                                                                                       0 /\
;                                                                                                                                                       (
;                                                                                                                                                         forall
;                                                                                                                                                           (return_val:
;                                                                                                                                                           Prims.nat)
;                                                                                                                                                         .
;                                                                                                                                                           return_val ==
;                                                                                                                                                           64 -
;                                                                                                                                                           b ==>
;                                                                                                                                                           (
;                                                                                                                                                             forall
;                                                                                                                                                               (pure_result:
;                                                                                                                                                               Prims.unit)
;                                                                                                                                                             .
;                                                                                                                                                               FStar.UInt64.v
;                                                                                                                                                                 hi
;                                                                                                                                                                %
;                                                                                                                                                               Prims.pow2
;                                                                                                                                                                 b
;                                                                                                                                                                *
;                                                                                                                                                               Prims.pow2
;                                                                                                                                                                 (
;                                                                                                                                                                   64 -
;                                                                                                                                                                   b
;                                                                                                                                                                 )
;                                                                                                                                                                <=
;                                                                                                                                                               Prims.pow2
;                                                                                                                                                                 (
;                                                                                                                                                                   b +
;                                                                                                                                                                   (64 -
;                                                                                                                                                                   b)
;                                                                                                                                                                 )
;                                                                                                                                                                -
;                                                                                                                                                               Prims.pow2
;                                                                                                                                                                 (
;                                                                                                                                                                   64 -
;                                                                                                                                                                   b
;                                                                                                                                                                 )
;                                                                                                                                                                ==>
;                                                                                                                                                               FStar.UInt.size
;                                                                                                                                                                 (
;                                                                                                                                                                   FStar.UInt64.v
;                                                                                                                                                                     pure_result
;                                                                                                                                                                    +
;                                                                                                                                                                   FStar.UInt64.v
;                                                                                                                                                                     pure_result
; 
;                                                                                                                                                                 )
;                                                                                                                                                                 64
;                                                                                                                                                                /\
;                                                                                                                                                               (
;                                                                                                                                                                 forall
;                                                                                                                                                                   (pure_result:
;                                                                                                                                                                   FStar.UInt64.t)
;                                                                                                                                                                 .
;                                                                                                                                                                   FStar.UInt64.v
;                                                                                                                                                                     pure_result
;                                                                                                                                                                    +
;                                                                                                                                                                   FStar.UInt64.v
;                                                                                                                                                                     pure_result
;                                                                                                                                                                    =
;                                                                                                                                                                   FStar.UInt64.v
;                                                                                                                                                                     pure_result
;                                                                                                                                                                    ==>
;                                                                                                                                                                   pure_result ==
;                                                                                                                                                                   FStar.UInt64.add
;                                                                                                                                                                     (
;                                                                                                                                                                       FStar.UInt64.shift_right
;                                                                                                                                                                         lo
;                                                                                                                                                                         s
; 
;                                                                                                                                                                     )
;                                                                                                                                                                     (
;                                                                                                                                                                       FStar.UInt64.shift_left
;                                                                                                                                                                         hi
;                                                                                                                                                                         (
;                                                                                                                                                                           FStar.UInt32.sub
;                                                                                                                                                                             FStar.UInt128.u32_64
;                                                                                                                                                                             s
; 
;                                                                                                                                                                         )
; 
;                                                                                                                                                                     )
;                                                                                                                                                                    ==>
;                                                                                                                                                                   (
;                                                                                                                                                                     forall
;                                                                                                                                                                       (return_val:
;                                                                                                                                                                       FStar.UInt64.t)
;                                                                                                                                                                     .
;                                                                                                                                                                       return_val ==
;                                                                                                                                                                       pure_result ==>
;                                                                                                                                                                       p
;                                                                                                                                                                         return_val
; 
;                                                                                                                                                                   )
;                                                                                                                                                               )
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
; While typechecking the top-level declaration ‘let add_u64_shift_right’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt64.t Dummy_value))
       (HasType @x1 (FStar.UInt64.t Dummy_value))
       (HasType @x2 Tm_refine_c7f8db3067cf5005a8929a372c0e9e9d))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.UInt128.fst(729,73-741,18); use=FStar.UInt128.fst(729,73-741,18)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_736a36f126e55a156e87d8a169910ef0 @x2))
          ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
          (and
           (implies
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(729,73-741,18)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(729,73-741,18)
             (FStar.UInt.size (FStar.UInt32.v @x2) (BoxInt 32)))
            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(728,48-728,57)
            (or
             label_1
             ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(729,73-741,18)
             (>= (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 0)))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Prims.nat)
               ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
               (= @x4 (FStar.UInt32.v @x2)))
              ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Prims.pos)
                  ;; def=Prims.fst(665,24-665,31); use=FStar.UInt128.fst(729,73-741,18)
                  (= (Prims.pow2 (FStar.UInt32.v @x2)) @x5))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                 (and
                  (implies
                   ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(729,73-741,18)
                   (> (BoxInt_proj_0 (Prims.pow2 (FStar.UInt32.v @x2))) (BoxInt_proj_0 (BoxInt 0)))
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(728,43-728,57)
                   (or
                    label_2
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(729,73-741,18)
                    (not (= (Prims.pow2 (FStar.UInt32.v @x2)) (BoxInt 0)))))
                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 Prims.nonzero)
                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                      (= @x6 (Prims.pow2 (FStar.UInt32.v @x2)))
                      ;; def=FStar.UInt128.fst(728,21-729,69); use=FStar.UInt128.fst(729,73-741,18)
                      (= (Prims.pow2 (FStar.UInt32.v @x2)) @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 Prims.int)
                         ;; def=FStar.UInt128.fst(728,21-729,69); use=FStar.UInt128.fst(729,73-741,18)
                         (=
                          (Prims.op_Division (FStar.UInt64.v @x1) (Prims.pow2 (FStar.UInt32.v @x2)))
                          @x7))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                        (and
                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(729,45-729,59)
                         (or
                          label_3
                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(729,73-741,18)
                          (>=
                           (BoxInt_proj_0 (Prims.op_Subtraction (BoxInt 64) (FStar.UInt32.v @x2)))
                           (BoxInt_proj_0 (BoxInt 0))))
                         ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 Prims.nat)
                             ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                             (= @x8 (Prims.op_Subtraction (BoxInt 64) (FStar.UInt32.v @x2))))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.pos)
                                ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(729,73-741,18)
                                (=
                                 (Prims.pow2 (Prims.op_Subtraction (BoxInt 64) (FStar.UInt32.v @x2)))
                                 @x9))
                               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.pos)
                                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                   (=
                                    @x10
                                    (Prims.pow2
                                     (Prims.op_Subtraction (BoxInt 64) (FStar.UInt32.v @x2))))
                                   ;; def=FStar.UInt128.fst(728,21-729,69); use=FStar.UInt128.fst(729,73-741,18)
                                   (=
                                    (Prims.pow2
                                     (Prims.op_Subtraction (BoxInt 64) (FStar.UInt32.v @x2)))
                                    @x10))
                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                  (forall ((@x11 Term))
                                   (! (implies
                                     (and
                                      (HasType @x11 Prims.int)
                                      ;; def=FStar.UInt128.fst(728,21-729,69); use=FStar.UInt128.fst(729,73-741,18)
                                      (=
                                       (Prims.op_Star
                                        (FStar.UInt64.v @x0)
                                        (Prims.pow2
                                         (Prims.op_Subtraction (BoxInt 64) (FStar.UInt32.v @x2))))
                                       @x11)
                                      ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(729,73-741,18)
                                      (>
                                       (BoxInt_proj_0 (Prims.pow2 (BoxInt 64)))
                                       (BoxInt_proj_0 (BoxInt 0))))
                                     ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(729,62-729,69)
                                     (or
                                      label_4
                                      ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(729,73-741,18)
                                      (not (= (Prims.pow2 (BoxInt 64)) (BoxInt 0)))))
                                    :qid @query.9)))
                                 :qid @query.8)))
                              :qid @query.7)))
                           :qid @query.6))))
                       :qid @query.5)))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero (FStar.UInt64.t Dummy_value)))
           ;; def=FStar.UInt128.fst(727,12-727,26); use=FStar.UInt128.fst(729,73-741,18)
           (not (= (FStar.UInt32.v @x2) (BoxInt 0)))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(729,73-741,18)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_5 (HasType @x4 (FStar.UInt64.t Dummy_value)))
               ;; def=FStar.UInt128.fst(728,21-729,69); use=FStar.UInt128.fst(729,73-741,18)
               (or
                label_6
                ;; def=FStar.UInt128.fst(728,21-729,69); use=FStar.UInt128.fst(729,73-741,18)
                (=
                 (FStar.UInt64.v @x4)
                 (Prims.op_Addition
                  (Prims.op_Division (FStar.UInt64.v @x1) (Prims.pow2 (FStar.UInt32.v @x2)))
                  (Prims.op_Modulus
                   (Prims.op_Star
                    (FStar.UInt64.v @x0)
                    (Prims.pow2 (Prims.op_Subtraction (BoxInt 64) (FStar.UInt32.v @x2))))
                   (Prims.pow2 (BoxInt 64)))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(729,73-741,18)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(729,73-741,18)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(729,73-741,18)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(729,73-741,18)
                (ApplyTT @x3 @x4)))
             :qid @query.11)))
          ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(730,16-730,27)
          (and
           ;; def=FStar.UInt64.fsti(208,12-208,28); use=FStar.UInt128.fst(730,16-730,27)
           (or
            label_7
            ;; def=FStar.UInt64.fsti(208,12-208,28); use=FStar.UInt128.fst(730,16-730,27)
            (< (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 64))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(730,16-730,27)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 (FStar.UInt64.t Dummy_value))
               ;; def=FStar.UInt64.fsti(209,21-209,68); use=FStar.UInt128.fst(730,16-730,27)
               (=
                (FStar.UInt.shift_right (BoxInt 64) (FStar.UInt64.v @x1) (FStar.UInt32.v @x2))
                (FStar.UInt64.v @x4))
               ;; def=FStar.UInt128.fst(730,6-730,32); use=FStar.UInt128.fst(730,6-730,32)
               (= (FStar.UInt64.shift_right @x1 @x2) @x4))
              ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(731,36-731,39)
              (and
               ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt128.fst(731,36-731,39)
               (or
                label_8
                ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt128.fst(731,36-731,39)
                (Valid
                 ;; def=FStar.UInt32.fsti(116,12-116,32); use=FStar.UInt128.fst(731,36-731,39)
                 (FStar.UInt.size
                  (Prims.op_Subtraction
                   (FStar.UInt32.v (FStar.UInt128.u32_64 Dummy_value))
                   (FStar.UInt32.v @x2))
                  (BoxInt 32))))
               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(731,36-731,39)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.UInt32.t Dummy_value))
                   ;; def=FStar.UInt32.fsti(117,21-117,36); use=FStar.UInt128.fst(731,36-731,39)
                   (=
                    (Prims.op_Subtraction
                     (FStar.UInt32.v (FStar.UInt128.u32_64 Dummy_value))
                     (FStar.UInt32.v @x2))
                    (FStar.UInt32.v @x5))
                   ;; def=FStar.UInt64.fsti(212,22-212,23); use=FStar.UInt128.fst(729,73-741,18)
                   (= (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2) @x5))
                  ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(731,17-731,27)
                  (and
                   ;; def=FStar.UInt64.fsti(213,12-213,28); use=FStar.UInt128.fst(731,17-731,27)
                   (or
                    label_9
                    ;; def=FStar.UInt64.fsti(213,12-213,28); use=FStar.UInt128.fst(731,17-731,27)
                    (<
                     (BoxInt_proj_0
                      (FStar.UInt32.v (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2)))
                     (BoxInt_proj_0 (BoxInt 64))))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(731,17-731,27)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (FStar.UInt64.t Dummy_value))
                       ;; def=FStar.UInt64.fsti(214,21-214,67); use=FStar.UInt128.fst(731,17-731,27)
                       (=
                        (FStar.UInt.shift_left
                         (BoxInt 64)
                         (FStar.UInt64.v @x0)
                         (FStar.UInt32.v (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2)))
                        (FStar.UInt64.v @x6))
                       ;; def=FStar.UInt128.fst(731,6-731,49); use=FStar.UInt128.fst(731,6-731,49)
                       (=
                        (FStar.UInt64.shift_left
                         @x0
                         (FStar.UInt32.sub (FStar.UInt128.u32_64 Dummy_value) @x2))
                        @x6))
                      ;; def=Prims.fst(381,28-381,49); use=FStar.UInt128.fst(729,73-741,18)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (FStar.UInt.uint_t (BoxInt 32)))
                          ;; def=FStar.UInt128.fst(732,6-732,17); use=FStar.UInt128.fst(732,6-732,17)
                          (= (FStar.UInt32.v @x2) @x7))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                         (and
                          (implies
                           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(733,30-733,31)
                           (Valid
                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(733,30-733,31)
                            (FStar.UInt.size @x7 (BoxInt 32)))
                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(733,30-733,31)
                           (or
                            label_10
                            ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(733,30-733,31)
                            (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0)))))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 (FStar.UInt.uint_t (BoxInt 32)))
                              ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(729,73-741,18)
                              (= @x7 @x8))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 Prims.pos)
                                 ;; def=Prims.fst(665,24-665,31); use=FStar.UInt128.fst(733,23-733,31)
                                 (= (Prims.pow2 @x7) @x9))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                (and
                                 (implies
                                  ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(733,25-733,31)
                                  (> (BoxInt_proj_0 (Prims.pow2 @x7)) (BoxInt_proj_0 (BoxInt 0)))
                                  ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(733,25-733,31)
                                  (or
                                   label_11
                                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(733,25-733,31)
                                   (not (= (Prims.pow2 @x7) (BoxInt 0)))))
                                 ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                 (forall ((@x10 Term))
                                  (! (implies
                                    (and
                                     (HasType @x10 Prims.nonzero)
                                     ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                     (= @x10 (Prims.pow2 @x7))
                                     ;; def=FStar.UInt128.fst(729,73-741,18); use=FStar.UInt128.fst(729,73-741,18)
                                     (= (Prims.pow2 @x7) @x10))
                                    ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Prims.int)
                                        ;; def=FStar.UInt128.fst(733,6-733,31); use=FStar.UInt128.fst(733,6-733,31)
                                        (=
                                         (Prims.op_Division (FStar.UInt64.v @x1) (Prims.pow2 @x7))
                                         @x11))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                       (and
                                        (implies
                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(734,31-734,32)
                                         (Valid
                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(734,31-734,32)
                                          (FStar.UInt.size @x7 (BoxInt 32)))
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(734,31-734,32)
                                         (or
                                          label_12
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(734,31-734,32)
                                          (>= (BoxInt_proj_0 @x7) (BoxInt_proj_0 (BoxInt 0)))))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (and
                                            (HasType @x12 (FStar.UInt.uint_t (BoxInt 32)))
                                            ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(729,73-741,18)
                                            (= @x7 @x12))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (and
                                               (HasType @x13 Prims.pos)
                                               ;; def=Prims.fst(659,23-659,30); use=FStar.UInt128.fst(734,24-734,32)
                                               (= (Prims.pow2 @x7) @x13))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                              (and
                                               (implies
                                                ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(734,26-734,32)
                                                (>
                                                 (BoxInt_proj_0 (Prims.pow2 @x7))
                                                 (BoxInt_proj_0 (BoxInt 0)))
                                                ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(734,26-734,32)
                                                (or
                                                 label_13
                                                 ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(734,26-734,32)
                                                 (not (= (Prims.pow2 @x7) (BoxInt 0)))))
                                               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x14 Prims.nonzero)
                                                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                   (= @x14 (Prims.pow2 @x7))
                                                   ;; def=FStar.UInt128.fst(729,73-741,18); use=FStar.UInt128.fst(729,73-741,18)
                                                   (= (Prims.pow2 @x7) @x14))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x15 Prims.int)
                                                      ;; def=FStar.UInt128.fst(729,73-741,18); use=FStar.UInt128.fst(729,73-741,18)
                                                      (=
                                                       (Prims.op_Modulus
                                                        (FStar.UInt64.v @x0)
                                                        (Prims.pow2 @x7))
                                                       @x15))
                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                     (and
                                                      ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(734,40-734,48)
                                                      (or
                                                       label_14
                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(734,40-734,48)
                                                       (>=
                                                        (BoxInt_proj_0
                                                         (Prims.op_Subtraction (BoxInt 64) @x7))
                                                        (BoxInt_proj_0 (BoxInt 0))))
                                                      ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                      (forall ((@x16 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x16 Prims.nat)
                                                          ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                          (=
                                                           @x16
                                                           (Prims.op_Subtraction (BoxInt 64) @x7)))
                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType @x17 Prims.pos)
                                                             ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(734,35-734,48)
                                                             (=
                                                              (Prims.pow2
                                                               (Prims.op_Subtraction (BoxInt 64) @x7))
                                                              @x17))
                                                            ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                            (forall ((@x18 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType @x18 Prims.pos)
                                                                ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                (=
                                                                 @x18
                                                                 (Prims.pow2
                                                                  (Prims.op_Subtraction
                                                                   (BoxInt 64)
                                                                   @x7)))
                                                                ;; def=FStar.UInt128.fst(729,73-741,18); use=FStar.UInt128.fst(729,73-741,18)
                                                                (=
                                                                 (Prims.pow2
                                                                  (Prims.op_Subtraction
                                                                   (BoxInt 64)
                                                                   @x7))
                                                                 @x18))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x19 Prims.int)
                                                                   ;; def=FStar.UInt128.fst(734,6-734,48); use=FStar.UInt128.fst(734,6-734,48)
                                                                   (=
                                                                    (Prims.op_Star
                                                                     (Prims.op_Modulus
                                                                      (FStar.UInt64.v @x0)
                                                                      (Prims.pow2 @x7))
                                                                     (Prims.pow2
                                                                      (Prims.op_Subtraction
                                                                       (BoxInt 64)
                                                                       @x7)))
                                                                    @x19))
                                                                  ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                  (and
                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(735,17-735,23)
                                                                   (or
                                                                    label_15
                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(735,17-735,23)
                                                                    (>=
                                                                     (BoxInt_proj_0
                                                                      (Prims.op_Subtraction
                                                                       (BoxInt 64)
                                                                       @x7))
                                                                     (BoxInt_proj_0 (BoxInt 0))))
                                                                   ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                                   (forall ((@x20 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x20 Prims.nat)
                                                                       ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                       (=
                                                                        @x20
                                                                        (Prims.op_Subtraction
                                                                         (BoxInt 64)
                                                                         @x7)))
                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                      (and
                                                                       (implies
                                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(735,24-735,25)
                                                                        (Valid
                                                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(735,24-735,25)
                                                                         (FStar.UInt.size
                                                                          @x7
                                                                          (BoxInt 32)))
                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(735,24-735,25)
                                                                        (or
                                                                         label_16
                                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(735,24-735,25)
                                                                         (>=
                                                                          (BoxInt_proj_0 @x7)
                                                                          (BoxInt_proj_0 (BoxInt 0)))))
                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType
                                                                            @x21
                                                                            (FStar.UInt.uint_t
                                                                             (BoxInt 32)))
                                                                           ;; def=FStar.Math.Lemmas.fsti(154,24-154,25); use=FStar.UInt128.fst(729,73-741,18)
                                                                           (= @x7 @x21))
                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(735,7-735,16)
                                                                          (forall ((@x22 Term))
                                                                           (! (implies
                                                                             (and
                                                                              (HasType
                                                                               @x22
                                                                               Prims.unit)
                                                                              ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(735,7-735,16)
                                                                              (=
                                                                               (Prims.op_Star
                                                                                (Prims.pow2
                                                                                 (Prims.op_Subtraction
                                                                                  (BoxInt 64)
                                                                                  @x7))
                                                                                (Prims.pow2 @x7))
                                                                               (Prims.pow2
                                                                                (Prims.op_Addition
                                                                                 (Prims.op_Subtraction
                                                                                  (BoxInt 64)
                                                                                  @x7)
                                                                                 @x7))))
                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                             (and
                                                                              (implies
                                                                               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(736,10-736,20)
                                                                               (Valid
                                                                                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(736,10-736,20)
                                                                                (FStar.UInt.size
                                                                                 (FStar.UInt64.v @x0)
                                                                                 (BoxInt 64)))
                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(736,10-736,20)
                                                                               (or
                                                                                label_17
                                                                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(736,10-736,20)
                                                                                (>=
                                                                                 (BoxInt_proj_0
                                                                                  (FStar.UInt64.v
                                                                                   @x0))
                                                                                 (BoxInt_proj_0
                                                                                  (BoxInt 0)))))
                                                                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                                              (forall ((@x23 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x23
                                                                                   Prims.nat)
                                                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                                  (=
                                                                                   @x23
                                                                                   (FStar.UInt64.v
                                                                                    @x0)))
                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                                 (and
                                                                                  ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(736,27-736,33)
                                                                                  (or
                                                                                   label_18
                                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(736,27-736,33)
                                                                                   (>=
                                                                                    (BoxInt_proj_0
                                                                                     (Prims.op_Subtraction
                                                                                      (BoxInt 64)
                                                                                      @x7))
                                                                                    (BoxInt_proj_0
                                                                                     (BoxInt 0))))
                                                                                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                                                  (forall
                                                                                    ((@x24 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x24
                                                                                       Prims.nat)
                                                                                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                                      (=
                                                                                       @x24
                                                                                       (Prims.op_Subtraction
                                                                                        (BoxInt 64)
                                                                                        @x7)))
                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                     (forall
                                                                                       ((@x25 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x25
                                                                                          Prims.pos)
                                                                                         ;; def=FStar.UInt128.fst(221,22-736,34); use=FStar.UInt128.fst(729,73-741,18)
                                                                                         (=
                                                                                          (Prims.pow2
                                                                                           (Prims.op_Subtraction
                                                                                            (BoxInt
                                                                                             64)
                                                                                            @x7))
                                                                                          @x25))
                                                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                                        (and
                                                                                         (implies
                                                                                          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(736,41-736,42)
                                                                                          (Valid
                                                                                           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(736,41-736,42)
                                                                                           (FStar.UInt.size
                                                                                            @x7
                                                                                            (BoxInt
                                                                                             32)))
                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(736,41-736,42)
                                                                                          (or
                                                                                           label_19
                                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(736,41-736,42)
                                                                                           (>=
                                                                                            (BoxInt_proj_0
                                                                                             @x7)
                                                                                            (BoxInt_proj_0
                                                                                             (BoxInt
                                                                                              0)))))
                                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                         (forall
                                                                                           ((@x26
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x26
                                                                                              (FStar.UInt.uint_t
                                                                                               (BoxInt
                                                                                                32)))
                                                                                             ;; def=Prims.fst(670,14-670,15); use=FStar.UInt128.fst(729,73-741,18)
                                                                                             (=
                                                                                              @x7
                                                                                              @x26))
                                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                            (forall
                                                                                              ((@x27
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x27
                                                                                                 Prims.pos)
                                                                                                ;; def=FStar.UInt128.fst(221,32-736,43); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                (=
                                                                                                 (Prims.pow2
                                                                                                  @x7)
                                                                                                 @x27))
                                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(736,2-736,9)
                                                                                               (forall
                                                                                                 ((@x28
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x28
                                                                                                    Prims.unit)
                                                                                                   ;; def=FStar.UInt128.fst(222,8-222,45); use=FStar.UInt128.fst(736,2-736,9)
                                                                                                   (=
                                                                                                    (Prims.op_Star
                                                                                                     (Prims.op_Modulus
                                                                                                      (FStar.UInt64.v
                                                                                                       @x0)
                                                                                                      (Prims.pow2
                                                                                                       @x7))
                                                                                                     (Prims.pow2
                                                                                                      (Prims.op_Subtraction
                                                                                                       (BoxInt
                                                                                                        64)
                                                                                                       @x7)))
                                                                                                    (Prims.op_Modulus
                                                                                                     (Prims.op_Star
                                                                                                      (FStar.UInt64.v
                                                                                                       @x0)
                                                                                                      (Prims.pow2
                                                                                                       (Prims.op_Subtraction
                                                                                                        (BoxInt
                                                                                                         64)
                                                                                                        @x7)))
                                                                                                     (Prims.op_Star
                                                                                                      (Prims.pow2
                                                                                                       (Prims.op_Subtraction
                                                                                                        (BoxInt
                                                                                                         64)
                                                                                                        @x7))
                                                                                                      (Prims.pow2
                                                                                                       @x7)))))
                                                                                                  ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(737,2-737,8)
                                                                                                  (and
                                                                                                   ;; def=FStar.UInt128.fst(737,9-737,31); use=FStar.UInt128.fst(737,2-737,8)
                                                                                                   (or
                                                                                                    label_20
                                                                                                    ;; def=FStar.UInt128.fst(737,9-737,31); use=FStar.UInt128.fst(737,2-737,8)
                                                                                                    (=
                                                                                                     (FStar.UInt64.v
                                                                                                      @x6)
                                                                                                     @x19))
                                                                                                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(737,2-737,8)
                                                                                                   (forall
                                                                                                     ((@x29
                                                                                                       Term))
                                                                                                    (! (implies
                                                                                                      (and
                                                                                                       (HasType
                                                                                                        @x29
                                                                                                        Prims.unit)
                                                                                                       ;; def=FStar.UInt128.fst(737,9-737,31); use=FStar.UInt128.fst(737,2-737,8)
                                                                                                       (=
                                                                                                        (FStar.UInt64.v
                                                                                                         @x6)
                                                                                                        @x19))
                                                                                                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                      (and
                                                                                                       (implies
                                                                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(738,28-738,29)
                                                                                                        (Valid
                                                                                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(738,28-738,29)
                                                                                                         (FStar.UInt.size
                                                                                                          @x7
                                                                                                          (BoxInt
                                                                                                           32)))
                                                                                                        ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(738,28-738,29)
                                                                                                        (and
                                                                                                         ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(738,28-738,29)
                                                                                                         (or
                                                                                                          label_21
                                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(738,28-738,29)
                                                                                                          (>=
                                                                                                           (BoxInt_proj_0
                                                                                                            @x7)
                                                                                                           (BoxInt_proj_0
                                                                                                            (BoxInt
                                                                                                             0))))
                                                                                                         ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(738,28-738,29)
                                                                                                         (or
                                                                                                          label_22
                                                                                                          ;; def=FStar.UInt128.fst(546,47-546,53); use=FStar.UInt128.fst(738,28-738,29)
                                                                                                          (<=
                                                                                                           (BoxInt_proj_0
                                                                                                            @x7)
                                                                                                           (BoxInt_proj_0
                                                                                                            (BoxInt
                                                                                                             64))))))
                                                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                       (forall
                                                                                                         ((@x30
                                                                                                           Term))
                                                                                                        (! (implies
                                                                                                          (and
                                                                                                           (HasType
                                                                                                            @x30
                                                                                                            (FStar.UInt.uint_t
                                                                                                             (BoxInt
                                                                                                              32)))
                                                                                                           ;; def=FStar.UInt128.fst(546,41-732,7); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                           (=
                                                                                                            @x7
                                                                                                            @x30))
                                                                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(738,2-738,16)
                                                                                                          (forall
                                                                                                            ((@x31
                                                                                                              Term))
                                                                                                           (! (implies
                                                                                                             (and
                                                                                                              (HasType
                                                                                                               @x31
                                                                                                               Prims.unit)
                                                                                                              ;; def=FStar.UInt128.fst(547,8-547,35); use=FStar.UInt128.fst(738,2-738,16)
                                                                                                              (<
                                                                                                               (BoxInt_proj_0
                                                                                                                (Prims.op_Division
                                                                                                                 (FStar.UInt64.v
                                                                                                                  @x1)
                                                                                                                 (Prims.pow2
                                                                                                                  @x7)))
                                                                                                               (BoxInt_proj_0
                                                                                                                (Prims.pow2
                                                                                                                 (Prims.op_Subtraction
                                                                                                                  (BoxInt
                                                                                                                   64)
                                                                                                                  @x7)))))
                                                                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                             (and
                                                                                                              ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(739,23-739,31)
                                                                                                              (or
                                                                                                               label_23
                                                                                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(739,23-739,31)
                                                                                                               (>=
                                                                                                                (BoxInt_proj_0
                                                                                                                 (Prims.op_Subtraction
                                                                                                                  (BoxInt
                                                                                                                   64)
                                                                                                                  @x7))
                                                                                                                (BoxInt_proj_0
                                                                                                                 (BoxInt
                                                                                                                  0))))
                                                                                                              ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                              (forall
                                                                                                                ((@x32
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (and
                                                                                                                  (HasType
                                                                                                                   @x32
                                                                                                                   Prims.nat)
                                                                                                                  ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                  (=
                                                                                                                   @x32
                                                                                                                   (Prims.op_Subtraction
                                                                                                                    (BoxInt
                                                                                                                     64)
                                                                                                                    @x7)))
                                                                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                 (forall
                                                                                                                   ((@x33
                                                                                                                     Term))
                                                                                                                  (! (implies
                                                                                                                    (and
                                                                                                                     (HasType
                                                                                                                      @x33
                                                                                                                      Prims.pos)
                                                                                                                     ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(739,18-739,31)
                                                                                                                     (=
                                                                                                                      (Prims.pow2
                                                                                                                       (Prims.op_Subtraction
                                                                                                                        (BoxInt
                                                                                                                         64)
                                                                                                                        @x7))
                                                                                                                      @x33))
                                                                                                                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                    (forall
                                                                                                                      ((@x34
                                                                                                                        Term))
                                                                                                                     (! (implies
                                                                                                                       (and
                                                                                                                        (HasType
                                                                                                                         @x34
                                                                                                                         Prims.pos)
                                                                                                                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                        (=
                                                                                                                         @x34
                                                                                                                         (Prims.pow2
                                                                                                                          (Prims.op_Subtraction
                                                                                                                           (BoxInt
                                                                                                                            64)
                                                                                                                           @x7)))
                                                                                                                        ;; def=FStar.UInt128.fst(729,73-741,18); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                        (=
                                                                                                                         (Prims.pow2
                                                                                                                          (Prims.op_Subtraction
                                                                                                                           (BoxInt
                                                                                                                            64)
                                                                                                                           @x7))
                                                                                                                         @x34))
                                                                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                       (forall
                                                                                                                         ((@x35
                                                                                                                           Term))
                                                                                                                        (! (implies
                                                                                                                          (and
                                                                                                                           (HasType
                                                                                                                            @x35
                                                                                                                            Prims.bool)
                                                                                                                           ;; def=Prims.fst(165,9-165,10); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                           (=
                                                                                                                            (Prims.op_LessThan
                                                                                                                             @x11
                                                                                                                             (Prims.pow2
                                                                                                                              (Prims.op_Subtraction
                                                                                                                               (BoxInt
                                                                                                                                64)
                                                                                                                               @x7)))
                                                                                                                            @x35))
                                                                                                                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                          (forall
                                                                                                                            ((@x36
                                                                                                                              Term))
                                                                                                                           (! (implies
                                                                                                                             (and
                                                                                                                              (HasType
                                                                                                                               @x36
                                                                                                                               Prims.prop)
                                                                                                                              ;; def=Prims.fst(620,13-620,14); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                              (=
                                                                                                                               (Prims.b2t
                                                                                                                                (Prims.op_LessThan
                                                                                                                                 @x11
                                                                                                                                 (Prims.pow2
                                                                                                                                  (Prims.op_Subtraction
                                                                                                                                   (BoxInt
                                                                                                                                    64)
                                                                                                                                   @x7))))
                                                                                                                               @x36))
                                                                                                                             ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(739,2-739,8)
                                                                                                                             (and
                                                                                                                              ;; def=FStar.UInt128.fst(739,9-739,32); use=FStar.UInt128.fst(739,2-739,8)
                                                                                                                              (or
                                                                                                                               label_24
                                                                                                                               ;; def=FStar.UInt128.fst(739,9-739,32); use=FStar.UInt128.fst(739,2-739,8)
                                                                                                                               (<
                                                                                                                                (BoxInt_proj_0
                                                                                                                                 @x11)
                                                                                                                                (BoxInt_proj_0
                                                                                                                                 (Prims.pow2
                                                                                                                                  (Prims.op_Subtraction
                                                                                                                                   (BoxInt
                                                                                                                                    64)
                                                                                                                                   @x7)))))
                                                                                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(739,2-739,8)
                                                                                                                              (forall
                                                                                                                                ((@x37
                                                                                                                                  Term))
                                                                                                                               (! (implies
                                                                                                                                 (and
                                                                                                                                  (HasType
                                                                                                                                   @x37
                                                                                                                                   Prims.unit)
                                                                                                                                  ;; def=FStar.UInt128.fst(739,9-739,32); use=FStar.UInt128.fst(739,2-739,8)
                                                                                                                                  (<
                                                                                                                                   (BoxInt_proj_0
                                                                                                                                    @x11)
                                                                                                                                   (BoxInt_proj_0
                                                                                                                                    (Prims.pow2
                                                                                                                                     (Prims.op_Subtraction
                                                                                                                                      (BoxInt
                                                                                                                                       64)
                                                                                                                                      @x7)))))
                                                                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                 (and
                                                                                                                                  (implies
                                                                                                                                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(740,15-740,25)
                                                                                                                                   (Valid
                                                                                                                                    ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(740,15-740,25)
                                                                                                                                    (FStar.UInt.size
                                                                                                                                     (FStar.UInt64.v
                                                                                                                                      @x0)
                                                                                                                                     (BoxInt
                                                                                                                                      64)))
                                                                                                                                   ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(740,15-740,25)
                                                                                                                                   (or
                                                                                                                                    label_25
                                                                                                                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(740,15-740,25)
                                                                                                                                    (>=
                                                                                                                                     (BoxInt_proj_0
                                                                                                                                      (FStar.UInt64.v
                                                                                                                                       @x0))
                                                                                                                                     (BoxInt_proj_0
                                                                                                                                      (BoxInt
                                                                                                                                       0)))))
                                                                                                                                  ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                  (forall
                                                                                                                                    ((@x38
                                                                                                                                      Term))
                                                                                                                                   (! (implies
                                                                                                                                     (and
                                                                                                                                      (HasType
                                                                                                                                       @x38
                                                                                                                                       Prims.nat)
                                                                                                                                      ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                      (=
                                                                                                                                       @x38
                                                                                                                                       (FStar.UInt64.v
                                                                                                                                        @x0)))
                                                                                                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                     (and
                                                                                                                                      (implies
                                                                                                                                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(740,26-740,27)
                                                                                                                                       (Valid
                                                                                                                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt128.fst(740,26-740,27)
                                                                                                                                        (FStar.UInt.size
                                                                                                                                         @x7
                                                                                                                                         (BoxInt
                                                                                                                                          32)))
                                                                                                                                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(740,26-740,27)
                                                                                                                                       (or
                                                                                                                                        label_26
                                                                                                                                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(740,26-740,27)
                                                                                                                                        (>=
                                                                                                                                         (BoxInt_proj_0
                                                                                                                                          @x7)
                                                                                                                                         (BoxInt_proj_0
                                                                                                                                          (BoxInt
                                                                                                                                           0)))))
                                                                                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                      (forall
                                                                                                                                        ((@x39
                                                                                                                                          Term))
                                                                                                                                       (! (implies
                                                                                                                                         (and
                                                                                                                                          (HasType
                                                                                                                                           @x39
                                                                                                                                           (FStar.UInt.uint_t
                                                                                                                                            (BoxInt
                                                                                                                                             32)))
                                                                                                                                          ;; def=FStar.UInt128.fst(538,28-732,7); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                          (=
                                                                                                                                           @x7
                                                                                                                                           @x39))
                                                                                                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                         (and
                                                                                                                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(740,28-740,36)
                                                                                                                                          (or
                                                                                                                                           label_27
                                                                                                                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(740,28-740,36)
                                                                                                                                           (>=
                                                                                                                                            (BoxInt_proj_0
                                                                                                                                             (Prims.op_Subtraction
                                                                                                                                              (BoxInt
                                                                                                                                               64)
                                                                                                                                              @x7))
                                                                                                                                            (BoxInt_proj_0
                                                                                                                                             (BoxInt
                                                                                                                                              0))))
                                                                                                                                          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                          (forall
                                                                                                                                            ((@x40
                                                                                                                                              Term))
                                                                                                                                           (! (implies
                                                                                                                                             (and
                                                                                                                                              (HasType
                                                                                                                                               @x40
                                                                                                                                               Prims.nat)
                                                                                                                                              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                              (=
                                                                                                                                               @x40
                                                                                                                                               (Prims.op_Subtraction
                                                                                                                                                (BoxInt
                                                                                                                                                 64)
                                                                                                                                                @x7)))
                                                                                                                                             ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(740,2-740,14)
                                                                                                                                             (forall
                                                                                                                                               ((@x41
                                                                                                                                                 Term))
                                                                                                                                              (! (implies
                                                                                                                                                (and
                                                                                                                                                 (HasType
                                                                                                                                                  @x41
                                                                                                                                                  Prims.unit)
                                                                                                                                                 ;; def=FStar.UInt128.fst(539,8-539,57); use=FStar.UInt128.fst(740,2-740,14)
                                                                                                                                                 (<=
                                                                                                                                                  (BoxInt_proj_0
                                                                                                                                                   (Prims.op_Star
                                                                                                                                                    (Prims.op_Modulus
                                                                                                                                                     (FStar.UInt64.v
                                                                                                                                                      @x0)
                                                                                                                                                     (Prims.pow2
                                                                                                                                                      @x7))
                                                                                                                                                    (Prims.pow2
                                                                                                                                                     (Prims.op_Subtraction
                                                                                                                                                      (BoxInt
                                                                                                                                                       64)
                                                                                                                                                      @x7))))
                                                                                                                                                  (BoxInt_proj_0
                                                                                                                                                   (Prims.op_Subtraction
                                                                                                                                                    (Prims.pow2
                                                                                                                                                     (Prims.op_Addition
                                                                                                                                                      @x7
                                                                                                                                                      (Prims.op_Subtraction
                                                                                                                                                       (BoxInt
                                                                                                                                                        64)
                                                                                                                                                       @x7)))
                                                                                                                                                    (Prims.pow2
                                                                                                                                                     (Prims.op_Subtraction
                                                                                                                                                      (BoxInt
                                                                                                                                                       64)
                                                                                                                                                      @x7))))))
                                                                                                                                                ;; def=Prims.fst(409,29-409,97); use=FStar.UInt128.fst(741,6-741,9)
                                                                                                                                                (and
                                                                                                                                                 ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt128.fst(741,6-741,9)
                                                                                                                                                 (or
                                                                                                                                                  label_28
                                                                                                                                                  ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt128.fst(741,6-741,9)
                                                                                                                                                  (Valid
                                                                                                                                                   ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt128.fst(741,6-741,9)
                                                                                                                                                   (FStar.UInt.size
                                                                                                                                                    (Prims.op_Addition
                                                                                                                                                     (FStar.UInt64.v
                                                                                                                                                      @x4)
                                                                                                                                                     (FStar.UInt64.v
                                                                                                                                                      @x6))
                                                                                                                                                    (BoxInt
                                                                                                                                                     64))))
                                                                                                                                                 ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(741,6-741,9)
                                                                                                                                                 (forall
                                                                                                                                                   ((@x42
                                                                                                                                                     Term))
                                                                                                                                                  (! (implies
                                                                                                                                                    (and
                                                                                                                                                     (HasType
                                                                                                                                                      @x42
                                                                                                                                                      (FStar.UInt64.t
                                                                                                                                                       Dummy_value))
                                                                                                                                                     ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt128.fst(741,6-741,9)
                                                                                                                                                     (=
                                                                                                                                                      (Prims.op_Addition
                                                                                                                                                       (FStar.UInt64.v
                                                                                                                                                        @x4)
                                                                                                                                                       (FStar.UInt64.v
                                                                                                                                                        @x6))
                                                                                                                                                      (FStar.UInt64.v
                                                                                                                                                       @x42))
                                                                                                                                                     ;; def=FStar.UInt128.fst(726,71-741,18); use=FStar.UInt128.fst(729,73-741,18)
                                                                                                                                                     (=
                                                                                                                                                      @x42
                                                                                                                                                      (FStar.UInt64.add
                                                                                                                                                       (FStar.UInt64.shift_right
                                                                                                                                                        @x1
                                                                                                                                                        @x2)
                                                                                                                                                       (FStar.UInt64.shift_left
                                                                                                                                                        @x0
                                                                                                                                                        (FStar.UInt32.sub
                                                                                                                                                         (FStar.UInt128.u32_64
                                                                                                                                                          Dummy_value)
                                                                                                                                                         @x2)))))
                                                                                                                                                    ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                                                                                                                    (forall
                                                                                                                                                      ((@x43
                                                                                                                                                        Term))
                                                                                                                                                     (! (implies
                                                                                                                                                       (and
                                                                                                                                                        (HasType
                                                                                                                                                         @x43
                                                                                                                                                         (FStar.UInt64.t
                                                                                                                                                          Dummy_value))
                                                                                                                                                        ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                                                                                                                        (=
                                                                                                                                                         @x43
                                                                                                                                                         @x42))
                                                                                                                                                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                                                                                                                       (Valid
                                                                                                                                                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                                                                                                                        (ApplyTT
                                                                                                                                                         @x3
                                                                                                                                                         @x43)))
                                                                                                                                                      :qid
                                                                                                                                                       @query.51)))
                                                                                                                                                   :qid
                                                                                                                                                    @query.50))))
                                                                                                                                               :qid
                                                                                                                                                @query.49)))
                                                                                                                                            :qid
                                                                                                                                             @query.48))))
                                                                                                                                        :qid
                                                                                                                                         @query.47))))
                                                                                                                                    :qid
                                                                                                                                     @query.46))))
                                                                                                                                :qid
                                                                                                                                 @query.45))))
                                                                                                                            :qid
                                                                                                                             @query.44)))
                                                                                                                         :qid
                                                                                                                          @query.43)))
                                                                                                                      :qid
                                                                                                                       @query.42)))
                                                                                                                   :qid
                                                                                                                    @query.41)))
                                                                                                                :qid
                                                                                                                 @query.40))))
                                                                                                            :qid
                                                                                                             @query.39)))
                                                                                                         :qid
                                                                                                          @query.38))))
                                                                                                     :qid
                                                                                                      @query.37))))
                                                                                                 :qid
                                                                                                  @query.36)))
                                                                                              :qid
                                                                                               @query.35)))
                                                                                           :qid
                                                                                            @query.34))))
                                                                                       :qid
                                                                                        @query.33)))
                                                                                    :qid @query.32))))
                                                                                :qid @query.31))))
                                                                            :qid @query.30)))
                                                                         :qid @query.29))))
                                                                     :qid @query.28))))
                                                                 :qid @query.27)))
                                                              :qid @query.26)))
                                                           :qid @query.25)))
                                                        :qid @query.24))))
                                                    :qid @query.23)))
                                                 :qid @query.22))))
                                             :qid @query.21)))
                                          :qid @query.20))))
                                      :qid @query.19)))
                                   :qid @query.18))))
                               :qid @query.17)))
                            :qid @query.16))))
                        :qid @query.15)))
                     :qid @query.14))))
                 :qid @query.13))))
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

; QUERY ID: (FStar.UInt128.add_u64_shift_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; haseq for Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
   (Valid (Prims.hasEq U_zero Prims.unit)))
  :named haseqTm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! ;; def=FStar.Tactics.V2.Derived.fst(142,9-142,13); use=FStar.Tactics.V2.Derived.fst(142,9-142,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
     (HasTypeFuel @u0 @x1 Prims.unit))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
    :qid refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
  :named refinement_interpretation_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement kinding
;;; Fact-ids: Name FStar.Tactics.V2.Derived.run_tactic; Namespace FStar.Tactics.V2.Derived
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Prims.nat) (n1: Prims.nat) (n2: Prims.nat{n2 <= n1}) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   n1 - n2 >= 0 /\
;   (forall (return_val: Prims.nat).
;       return_val == n1 - n2 ==>
;       (forall (any_result: Prims.pos).
;           Prims.pow2 (n1 - n2) == any_result ==>
;           (forall (return_val: Prims.pos).
;               return_val == Prims.pow2 (n1 - n2) ==>
;               Prims.pow2 (n1 - n2) == return_val ==>
;               (forall (any_result: Prims.int).
;                   a * Prims.pow2 (n1 - n2) == any_result ==>
;                   Prims.pow2 n2 > 0 ==> Prims.pow2 n2 <> 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.UInt128.mul_pow2_diff’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=FStar.UInt128.fst(743,0-744,53); use=FStar.UInt128.fst(743,0-744,53)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x1))
       (HasType @x3 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(744,8-744,53)
      (and
       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(744,18-744,27)
       (or
        label_1
        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(744,18-744,27)
        (>= (BoxInt_proj_0 (Prims.op_Subtraction @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(744,8-744,53)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Prims.nat)
           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(744,8-744,53)
           (= @x4 (Prims.op_Subtraction @x1 @x2)))
          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(744,8-744,53)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.pos)
              ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(744,13-744,27)
              (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x5))
             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(744,8-744,53)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 Prims.pos)
                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(744,8-744,53)
                 (= @x6 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                 ;; def=FStar.UInt128.fst(744,8-744,53); use=FStar.UInt128.fst(744,8-744,53)
                 (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x6))
                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(744,8-744,53)
                (forall ((@x7 Term))
                 (! (implies
                   (and
                    (HasType @x7 Prims.int)
                    ;; def=Prims.fst(160,41-160,42); use=FStar.UInt128.fst(744,8-744,53)
                    (= (Prims.op_Star @x0 (Prims.pow2 (Prims.op_Subtraction @x1 @x2))) @x7)
                    ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(744,45-744,52)
                    (> (BoxInt_proj_0 (Prims.pow2 @x2)) (BoxInt_proj_0 (BoxInt 0))))
                   ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(744,45-744,52)
                   (or
                    label_2
                    ;; def=Prims.fst(648,22-648,28); use=FStar.UInt128.fst(744,45-744,52)
                    (not (= (Prims.pow2 @x2) (BoxInt 0)))))
                  :qid @query.4)))
               :qid @query.3)))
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

; QUERY ID: (FStar.UInt128.mul_pow2_diff, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_afd51579b90d50ea23e03b743a1fa001 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_afd51579b90d50ea23e03b743a1fa001 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt128.fst(216,30-216,40); use=FStar.UInt128.fst(747,2-747,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(747,2-747,16)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_afd51579b90d50ea23e03b743a1fa001))
    :qid refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
  :named refinement_interpretation_Tm_refine_afd51579b90d50ea23e03b743a1fa001))
; haseq for Tm_refine_afd51579b90d50ea23e03b743a1fa001
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_afd51579b90d50ea23e03b743a1fa001))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_afd51579b90d50ea23e03b743a1fa001))
; Encoding query formula : forall (a: Prims.nat) (n1: Prims.nat) (n2: Prims.nat{n2 <= n1}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         a * Prims.pow2 (n1 - n2) == a * Prims.pow2 n1 / Prims.pow2 n2 ==> p pure_result) ==>
;     n1 - n2 >= 0 /\
;     (forall (return_val: Prims.nat).
;         return_val == n1 - n2 ==>
;         (forall (any_result: Prims.pos).
;             Prims.pow2 (n1 - n2) == any_result ==>
;             (forall (return_val: Prims.pos).
;                 return_val == Prims.pow2 (n1 - n2) ==>
;                 Prims.pow2 (n1 - n2) == return_val ==>
;                 (forall (pure_result: Prims.unit).
;                     a * Prims.pow2 (n1 - n2) * Prims.pow2 n2 =
;                     a * (Prims.pow2 (n1 - n2) * Prims.pow2 n2) ==>
;                     n1 - n2 >= 0 /\
;                     (forall (return_val: Prims.nat).
;                         return_val == n1 - n2 ==>
;                         (forall (any_result: Prims.pos).
;                             Prims.pow2 (n1 - n2) == any_result ==>
;                             (forall (return_val: Prims.pos).
;                                 return_val == Prims.pow2 (n1 - n2) ==>
;                                 Prims.pow2 (n1 - n2) == return_val ==>
;                                 (forall (any_result: Prims.int).
;                                     a * Prims.pow2 (n1 - n2) == any_result ==>
;                                     a * Prims.pow2 (n1 - n2) >= 0 /\
;                                     (forall (return_val: Prims.nat).
;                                         return_val == a * Prims.pow2 (n1 - n2) ==>
;                                         a * Prims.pow2 (n1 - n2) == return_val ==>
;                                         (Prims.pow2 n2 > 0 ==>
;                                           Prims.pow2 n2 >= 0 /\ Prims.pow2 n2 > 0) /\
;                                         (forall (return_val: k: Prims.nat{k > 0}).
;                                             return_val == Prims.pow2 n2 ==>
;                                             (forall (pure_result: Prims.unit).
;                                                 a * Prims.pow2 (n1 - n2) * Prims.pow2 n2 /
;                                                 Prims.pow2 n2 ==
;                                                 a * Prims.pow2 (n1 - n2) ==>
;                                                 n1 - n2 >= 0 /\
;                                                 (forall (return_val: Prims.nat).
;                                                     return_val == n1 - n2 ==>
;                                                     (forall (pure_result: Prims.unit).
;                                                         Prims.pow2 (n1 - n2) * Prims.pow2 n2 =
;                                                         Prims.pow2 (n1 - n2 + n2) ==>
;                                                         p pure_result)))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mul_pow2_diff’
(push) ;; push{0
; <fuel='0' ifuel='0'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel ZFuel) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       (HasType @x1 Prims.nat)
       (HasType @x2 (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(746,2-748,29)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.UInt128.fst(744,8-744,53); use=FStar.UInt128.fst(746,2-748,29)
              (or
               label_2
               ;; def=FStar.UInt128.fst(744,8-744,53); use=FStar.UInt128.fst(746,2-748,29)
               (=
                (Prims.op_Star @x0 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                (Prims.op_Division (Prims.op_Star @x0 (Prims.pow2 @x1)) (Prims.pow2 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(746,2-748,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(746,2-748,29)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(746,2-748,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(746,2-748,29)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(746,2-748,29)
         (and
          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(746,31-746,38)
          (or
           label_3
           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(746,31-746,38)
           (>= (BoxInt_proj_0 (Prims.op_Subtraction @x1 @x2)) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(746,2-748,29)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(746,2-748,29)
              (= @x4 (Prims.op_Subtraction @x1 @x2)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(746,2-748,29)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.pos)
                 ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(746,25-746,39)
                 (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x5))
                ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(746,2-748,29)
                (forall ((@x6 Term))
                 (! (implies
                   (and
                    (HasType @x6 Prims.pos)
                    ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(746,2-748,29)
                    (= @x6 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                    ;; def=FStar.Math.Lemmas.fsti(65,30-65,31); use=FStar.UInt128.fst(746,2-748,29)
                    (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x6))
                   ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(746,7-746,22)
                   (forall ((@x7 Term))
                    (! (implies
                      (and
                       (HasType @x7 Prims.unit)
                       ;; def=FStar.Math.Lemmas.fsti(66,2-66,27); use=FStar.UInt128.fst(746,7-746,22)
                       (=
                        (Prims.op_Star
                         (Prims.op_Star @x0 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                         (Prims.pow2 @x2))
                        (Prims.op_Star
                         @x0
                         (Prims.op_Star (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) (Prims.pow2 @x2)))))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(746,2-748,29)
                      (and
                       ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(747,27-747,36)
                       (or
                        label_4
                        ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(747,27-747,36)
                        (>=
                         (BoxInt_proj_0 (Prims.op_Subtraction @x1 @x2))
                         (BoxInt_proj_0 (BoxInt 0))))
                       ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(746,2-748,29)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Prims.nat)
                           ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(746,2-748,29)
                           (= @x8 (Prims.op_Subtraction @x1 @x2)))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(746,2-748,29)
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Prims.pos)
                              ;; def=Prims.fst(670,28-670,31); use=FStar.UInt128.fst(747,22-747,36)
                              (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x9))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(746,2-748,29)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 Prims.pos)
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(746,2-748,29)
                                 (= @x10 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                 ;; def=FStar.UInt128.fst(746,2-748,29); use=FStar.UInt128.fst(746,2-748,29)
                                 (= (Prims.pow2 (Prims.op_Subtraction @x1 @x2)) @x10))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.UInt128.fst(746,2-748,29)
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 Prims.int)
                                    ;; def=FStar.UInt128.fst(216,23-747,37); use=FStar.UInt128.fst(747,2-747,37)
                                    (=
                                     (Prims.op_Star @x0 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                     @x11))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(746,2-748,29)
                                   (and
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(747,17-747,37)
                                    (or
                                     label_5
                                     ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(747,17-747,37)
                                     (>=
                                      (BoxInt_proj_0
                                       (Prims.op_Star
                                        @x0
                                        (Prims.pow2 (Prims.op_Subtraction @x1 @x2))))
                                      (BoxInt_proj_0 (BoxInt 0))))
                                    ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(746,2-748,29)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (and
                                        (HasType @x12 Prims.nat)
                                        ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(746,2-748,29)
                                        (=
                                         @x12
                                         (Prims.op_Star
                                          @x0
                                          (Prims.pow2 (Prims.op_Subtraction @x1 @x2))))
                                        ;; def=FStar.UInt128.fst(216,21-747,37); use=FStar.UInt128.fst(746,2-748,29)
                                        (=
                                         (Prims.op_Star
                                          @x0
                                          (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                         @x12))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(746,2-748,29)
                                       (and
                                        (implies
                                         ;; def=Prims.fst(645,18-645,23); use=FStar.UInt128.fst(747,38-747,47)
                                         (>
                                          (BoxInt_proj_0 (Prims.pow2 @x2))
                                          (BoxInt_proj_0 (BoxInt 0)))
                                         ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(747,38-747,47)
                                         (and
                                          ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(747,38-747,47)
                                          (or
                                           label_6
                                           ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(747,38-747,47)
                                           (>=
                                            (BoxInt_proj_0 (Prims.pow2 @x2))
                                            (BoxInt_proj_0 (BoxInt 0))))
                                          ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(747,38-747,47)
                                          (or
                                           label_7
                                           ;; def=FStar.UInt128.fst(216,36-216,39); use=FStar.UInt128.fst(747,38-747,47)
                                           (>
                                            (BoxInt_proj_0 (Prims.pow2 @x2))
                                            (BoxInt_proj_0 (BoxInt 0))))))
                                        ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(746,2-748,29)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 Tm_refine_afd51579b90d50ea23e03b743a1fa001)
                                            ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(746,2-748,29)
                                            (= @x13 (Prims.pow2 @x2)))
                                           ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(747,2-747,16)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType @x14 Prims.unit)
                                               ;; def=FStar.UInt128.fst(217,8-217,26); use=FStar.UInt128.fst(747,2-747,16)
                                               (=
                                                (Prims.op_Division
                                                 (Prims.op_Star
                                                  (Prims.op_Star
                                                   @x0
                                                   (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))
                                                  (Prims.pow2 @x2))
                                                 (Prims.pow2 @x2))
                                                (Prims.op_Star
                                                 @x0
                                                 (Prims.pow2 (Prims.op_Subtraction @x1 @x2)))))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.UInt128.fst(746,2-748,29)
                                              (and
                                               ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(748,17-748,26)
                                               (or
                                                label_8
                                                ;; def=Prims.fst(642,18-642,24); use=FStar.UInt128.fst(748,17-748,26)
                                                (>=
                                                 (BoxInt_proj_0 (Prims.op_Subtraction @x1 @x2))
                                                 (BoxInt_proj_0 (BoxInt 0))))
                                               ;; def=Prims.fst(322,2-322,58); use=FStar.UInt128.fst(746,2-748,29)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.nat)
                                                   ;; def=Prims.fst(322,26-322,41); use=FStar.UInt128.fst(746,2-748,29)
                                                   (= @x15 (Prims.op_Subtraction @x1 @x2)))
                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.UInt128.fst(748,7-748,16)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x16 Prims.unit)
                                                      ;; def=FStar.Math.Lemmas.fsti(155,11-155,43); use=FStar.UInt128.fst(748,7-748,16)
                                                      (=
                                                       (Prims.op_Star
                                                        (Prims.pow2 (Prims.op_Subtraction @x1 @x2))
                                                        (Prims.pow2 @x2))
                                                       (Prims.pow2
                                                        (Prims.op_Addition
                                                         (Prims.op_Subtraction @x1 @x2)
                                                         @x2))))
                                                     ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(748,7-748,16)
                                                     (Valid
                                                      ;; def=Prims.fst(409,83-409,96); use=FStar.UInt128.fst(748,7-748,16)
                                                      (ApplyTT @x3 @x16)))
                                                    :qid @query.15)))
                                                 :qid @query.14))))
                                             :qid @query.13)))
                                          :qid @query.12))))
                                      :qid @query.11))))
                                  :qid @query.10)))
                               :qid @query.9)))
                            :qid @query.8)))
                         :qid @query.7))))
                     :qid @query.6)))
                  :qid @query.5)))
               :qid @query.4)))
            :qid @query.3))))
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

; QUERY ID: (FStar.UInt128.mul_pow2_diff, 2)
; STATUS: unsat
