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
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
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
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Addition@tok () Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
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
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.unit () Term)
; Constructor
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t (Term Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@d (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l (Term) Term)
; Projector
(declare-fun Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n (Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.array_swap_post (Universe Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.bezout (Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.bezout_prop (Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.bezout_prop_ (Term Term Term Term Term Term Term) Term)
; Constructor
(declare-fun Pulse.Lib.Swap.Spec.bezout_t () Term)
(declare-fun Pulse.Lib.Swap.Spec.iter_fun (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump (Term Term Term) Term)
(declare-fun Pulse.Lib.Swap.Spec.jump@tok () Term)
(declare-fun Pulse.Lib.Swap.Spec.nat_up_to (Term) Term)
; _: int -> _: int -> int
(declare-fun Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 () Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; _: t -> Prims.GTot t
(declare-fun Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 (Term Universe) Term)
; n: pos -> l: nat -> x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2 () Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_763fc226cd7e5ac41e323fb686f29adf (Term Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
(define-fun is-Pulse.Lib.Swap.Spec.Mkbezout_t ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 112)
  (=
   __@x0
   (Pulse.Lib.Swap.Spec.Mkbezout_t
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@d __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n __@x0)
    (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.int_multiply_cm; Namespace FStar.Algebra.CommMonoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Star@tok))
  :named @kick_partial_app_1dfe2940aab437e3a51b0ac4a69b8081))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_coverage; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Swap.Spec.jump@tok))
  :named @kick_partial_app_ada738780ea127968515eeccddea1553))
; kick_partial_app
;;; Fact-ids: Name FStar.Algebra.CommMonoid.int_plus_cm; Namespace FStar.Algebra.CommMonoid
(assert
 (! (Valid (ApplyTT __uu__PartialApp Prims.op_Addition@tok))
  :named @kick_partial_app_e6040789326ec4b020bc6baa631c67f4))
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
; interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u2))
     ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
     (forall ((@x3 Term))
      (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) @x1))
       :pattern ((ApplyTT @x0 @x3))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u2)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
; interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(192,6-195,20); use=Pulse.Lib.Swap.Spec.fst(192,6-195,20)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(192,6-195,20); use=Pulse.Lib.Swap.Spec.fst(192,6-195,20)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.pos)
          (HasType @x2 Prims.nat)
          (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Swap.Spec.fst(192,6-195,20); use=Pulse.Lib.Swap.Spec.fst(192,6-195,20)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.pos) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2.2))))
    :pattern ((HasTypeZ @x0 Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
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
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 112 (Term_constr_id (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Lib.Swap.Spec.Mkbezout_t))
  :named constructor_distinct_Pulse.Lib.Swap.Spec.Mkbezout_t))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (= 106 (Term_constr_id Pulse.Lib.Swap.Spec.bezout_t))
  :named constructor_distinct_Pulse.Lib.Swap.Spec.bezout_t))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
      Pulse.Lib.Swap.Spec.bezout_t)
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      (HasTypeFuel @u0 @x2 Prims.nat)
      (HasTypeFuel @u0 @x3 Prims.nat)
      (HasTypeFuel @u0 @x4 Prims.int)
      (HasTypeFuel @u0 @x5 Prims.int)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
       Pulse.Lib.Swap.Spec.bezout_t))
    :qid data_elim_Pulse.Lib.Swap.Spec.Mkbezout_t))
  :named data_elim_Pulse.Lib.Swap.Spec.Mkbezout_t))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.pos)
      (HasTypeFuel @u0 @x2 Prims.nat)
      (HasTypeFuel @u0 @x3 Prims.nat)
      (HasTypeFuel @u0 @x4 Prims.int)
      (HasTypeFuel @u0 @x5 Prims.int))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
      Pulse.Lib.Swap.Spec.bezout_t))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
       Pulse.Lib.Swap.Spec.bezout_t))
    :qid data_typing_intro_Pulse.Lib.Swap.Spec.Mkbezout_t@tok))
  :named data_typing_intro_Pulse.Lib.Swap.Spec.Mkbezout_t@tok))
; Equation for Pulse.Lib.Swap.Spec.array_swap_post
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_post; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(594,4-594,19); use=Pulse.Lib.Swap.Spec.fst(594,4-594,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.array_swap_post @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.eq2 U_zero Prims.nat @x3 (FStar.Seq.Base.length @u0 @x1 @x2))
        (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) @x4)))
       (Prims.b2t (Prims.op_LessThanOrEqual @x4 @x3)))
      (FStar.Seq.Base.equal
       @u0
       @x1
       @x5
       (FStar.Seq.Base.append
        @u0
        @x1
        (FStar.Seq.Base.slice @u0 @x1 @x2 @x4 @x3)
        (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) @x4)))))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_post @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_Pulse.Lib.Swap.Spec.array_swap_post))
  :named defn_equation_Pulse.Lib.Swap.Spec.array_swap_post))
; Equation for Pulse.Lib.Swap.Spec.bezout_prop'
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop'; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(80,4-80,16); use=Pulse.Lib.Swap.Spec.fst(80,4-80,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_and
      (Prims.l_and
       (Prims.eq2 U_zero Prims.int @x0 (Prims.op_Star @x2 @x3))
       (Prims.eq2 U_zero Prims.int @x1 (Prims.op_Star @x2 @x4)))
      (Prims.eq2
       U_zero
       Prims.int
       @x2
       (Prims.op_Addition (Prims.op_Star @x0 @x5) (Prims.op_Star @x1 @x6)))))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_Pulse.Lib.Swap.Spec.bezout_prop_))
  :named defn_equation_Pulse.Lib.Swap.Spec.bezout_prop_))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; Equation for Pulse.Lib.Swap.Spec.array_swap_post
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_post; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(594,4-594,19); use=Pulse.Lib.Swap.Spec.fst(594,4-594,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (Pulse.Lib.Swap.Spec.array_swap_post @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=Pulse.Lib.Swap.Spec.fst(602,4-605,66); use=Pulse.Lib.Swap.Spec.fst(602,4-605,66)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(602,4-602,22); use=Pulse.Lib.Swap.Spec.fst(602,4-602,22)
      (= @x3 (FStar.Seq.Base.length @u0 @x1 @x2))
      ;; def=Pulse.Lib.Swap.Spec.fst(603,4-603,10); use=Pulse.Lib.Swap.Spec.fst(603,4-603,10)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x4))
      ;; def=Pulse.Lib.Swap.Spec.fst(604,4-604,10); use=Pulse.Lib.Swap.Spec.fst(604,4-604,10)
      (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 @x3))
      ;; def=Pulse.Lib.Swap.Spec.fst(605,4-605,66); use=Pulse.Lib.Swap.Spec.fst(605,4-605,66)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(605,4-605,66); use=Pulse.Lib.Swap.Spec.fst(605,4-605,66)
       (FStar.Seq.Base.equal
        @u0
        @x1
        @x5
        (FStar.Seq.Base.append
         @u0
         @x1
         (FStar.Seq.Base.slice @u0 @x1 @x2 @x4 @x3)
         (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 0) @x4))))))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_post @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Lib.Swap.Spec.array_swap_post))
  :named equation_Pulse.Lib.Swap.Spec.array_swap_post))
; Equation for Pulse.Lib.Swap.Spec.bezout
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(100,4-100,10); use=Pulse.Lib.Swap.Spec.fst(100,4-100,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Swap.Spec.bezout @x0 @x1) (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1))
    :pattern ((Pulse.Lib.Swap.Spec.bezout @x0 @x1))
    :qid equation_Pulse.Lib.Swap.Spec.bezout))
  :named equation_Pulse.Lib.Swap.Spec.bezout))
; Equation for Pulse.Lib.Swap.Spec.bezout_prop
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(93,4-93,15); use=Pulse.Lib.Swap.Spec.fst(93,4-93,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2)
     (Pulse.Lib.Swap.Spec.bezout_prop_
      @x0
      @x1
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x2)))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Swap.Spec.bezout_prop))
  :named equation_Pulse.Lib.Swap.Spec.bezout_prop))
; Equation for Pulse.Lib.Swap.Spec.bezout_prop'
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop'; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(80,4-80,16); use=Pulse.Lib.Swap.Spec.fst(80,4-80,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
     ;; def=Pulse.Lib.Swap.Spec.fst(89,2-91,24); use=Pulse.Lib.Swap.Spec.fst(89,2-91,24)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(89,2-89,14); use=Pulse.Lib.Swap.Spec.fst(89,2-89,14)
      (= @x0 (Prims.op_Star @x2 @x3))
      ;; def=Pulse.Lib.Swap.Spec.fst(90,2-90,14); use=Pulse.Lib.Swap.Spec.fst(90,2-90,14)
      (= @x1 (Prims.op_Star @x2 @x4))
      ;; def=Pulse.Lib.Swap.Spec.fst(91,2-91,24); use=Pulse.Lib.Swap.Spec.fst(91,2-91,24)
      (= @x2 (Prims.op_Addition (Prims.op_Star @x0 @x5) (Prims.op_Star @x1 @x6)))))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_Pulse.Lib.Swap.Spec.bezout_prop_))
  :named equation_Pulse.Lib.Swap.Spec.bezout_prop_))
; Equation for Pulse.Lib.Swap.Spec.jump
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2) (Prims.op_Modulus (Prims.op_Addition @x2 @x1) @x0))
    :pattern ((Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2))
    :qid equation_Pulse.Lib.Swap.Spec.jump))
  :named equation_Pulse.Lib.Swap.Spec.jump))
; Equation for Pulse.Lib.Swap.Spec.nat_up_to
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.nat_up_to; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(189,4-189,13); use=Pulse.Lib.Swap.Spec.fst(189,4-189,13)
  (forall ((@x0 Term))
   (! (= (Pulse.Lib.Swap.Spec.nat_up_to @x0) (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
    :pattern ((Pulse.Lib.Swap.Spec.nat_up_to @x0))
    :qid equation_Pulse.Lib.Swap.Spec.nat_up_to))
  :named equation_Pulse.Lib.Swap.Spec.nat_up_to))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Swap.Spec.iter_fun
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u1))
      (HasType @x4 Prims.nat)
      (HasType @x5 @x2))
     (=
      (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let ((@lb6 (Prims.op_Equality Prims.int @x4 (BoxInt 0))))
       (ite
        (= @lb6 (BoxBool true))
        @x5
        (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
         @u0
         @u1
         @x2
         @x3
         (Prims.op_Subtraction @x4 (BoxInt 1))
         (ApplyTT @x3 @x5))))))
    :weight 0
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Lib.Swap.Spec.bezout_t)
     (is-Pulse.Lib.Swap.Spec.Mkbezout_t @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Lib.Swap.Spec.bezout_t))
    :qid fuel_guarded_inversion_Pulse.Lib.Swap.Spec.bezout_t))
  :named fuel_guarded_inversion_Pulse.Lib.Swap.Spec.bezout_t))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.Lib.Swap.Spec.jump@tok Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
     ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2) @x3)
        (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x3))
       :pattern ((Pulse.Lib.Swap.Spec.jump @x1 @x2 @x3))
       :qid function_token_typing_Pulse.Lib.Swap.Spec.jump.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Swap.Spec.jump@tok))
    :qid function_token_typing_Pulse.Lib.Swap.Spec.jump))
  :named function_token_typing_Pulse.Lib.Swap.Spec.jump))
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
; haseq for Tm_refine_763fc226cd7e5ac41e323fb686f29adf
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(104,2-104,37); use=Pulse.Lib.Swap.Spec.fst(104,2-104,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Swap.Spec.bezout_t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1))))
    :qid haseqTm_refine_763fc226cd7e5ac41e323fb686f29adf))
  :named haseqTm_refine_763fc226cd7e5ac41e323fb686f29adf))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (HasType Pulse.Lib.Swap.Spec.bezout_t (Tm_type U_zero))
  :named kinding_Pulse.Lib.Swap.Spec.bezout_t@tok))
; kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! (HasType Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623 (Tm_type U_zero))
  :named kinding_Tm_arrow_47fc285d7b44e13bcb7e420cbfc55623))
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
; kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(179,4-179,5); use=Pulse.Lib.Swap.Spec.fst(180,7-180,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
  :named kinding_Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061))
; kinding_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (HasType Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2 (Tm_type U_zero))
  :named kinding_Tm_ghost_arrow_b700c3dd759d225f0aa65b2ce31374b2))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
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
; Lemma: Pulse.Lib.Swap.Spec.bezout_pos_le
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_pos_le; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1)))
     ;; def=Pulse.Lib.Swap.Spec.fst(262,2-262,25); use=Pulse.Lib.Swap.Spec.fst(262,2-262,25)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(262,3-262,11); use=Pulse.Lib.Swap.Spec.fst(262,3-262,11)
      (<= (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)) (BoxInt_proj_0 @x0))
      ;; def=Pulse.Lib.Swap.Spec.fst(262,15-262,24); use=Pulse.Lib.Swap.Spec.fst(262,15-262,24)
      (>
       (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
       (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid lemma_Pulse.Lib.Swap.Spec.bezout_pos_le))
  :named lemma_Pulse.Lib.Swap.Spec.bezout_pos_le))
; Lemma: Pulse.Lib.Swap.Spec.bezout_q_eq
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_q_eq; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1)))
     ;; def=Pulse.Lib.Swap.Spec.fst(174,2-174,22); use=Pulse.Lib.Swap.Spec.fst(174,2-174,22)
     (=
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)
      (Prims.op_Division @x0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2))))
    :pattern
     ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2)
      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2))
    :qid lemma_Pulse.Lib.Swap.Spec.bezout_q_eq))
  :named lemma_Pulse.Lib.Swap.Spec.bezout_q_eq))
; Lemma: Pulse.Lib.Swap.Spec.iter_succ_l
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_succ_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u0))
      (HasType @x3 Prims.nat)
      (HasType @x4 @x1))
     ;; def=Pulse.Lib.Swap.Spec.fst(574,2-574,46); use=Pulse.Lib.Swap.Spec.fst(574,2-574,46)
     (=
      (ApplyTT @x2 (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4))
      (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
       ZFuel
       @u0
       @x1
       @x2
       (Prims.op_Addition @x3 (BoxInt 1))
       @x4)))
    :pattern
     ((ApplyTT @x2 (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_Pulse.Lib.Swap.Spec.iter_succ_l))
  :named lemma_Pulse.Lib.Swap.Spec.iter_succ_l))
; Lemma: Pulse.Lib.Swap.Spec.jump_iter_inj
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_iter_inj; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      (HasType @x2 Pulse.Lib.Swap.Spec.bezout_t)
      (HasType @x3 Prims.nat)
      (HasType @x4 Prims.nat)
      (HasType @x5 Prims.nat)
      (HasType @x6 Prims.nat)
      ;; def=Pulse.Lib.Swap.Spec.fst(485,4-485,9); use=Pulse.Lib.Swap.Spec.fst(485,4-485,9)
      (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Swap.Spec.fst(486,4-486,9); use=Pulse.Lib.Swap.Spec.fst(486,4-486,9)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(487,4-487,21)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(487,4-487,21); use=Pulse.Lib.Swap.Spec.fst(487,4-487,21)
       (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
      ;; def=Pulse.Lib.Swap.Spec.fst(488,4-488,12); use=Pulse.Lib.Swap.Spec.fst(488,4-488,12)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(489,4-489,12); use=Pulse.Lib.Swap.Spec.fst(489,4-489,12)
      (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(490,4-490,14); use=Pulse.Lib.Swap.Spec.fst(490,4-490,14)
      (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(491,4-491,14); use=Pulse.Lib.Swap.Spec.fst(491,4-491,14)
      (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(492,4-492,58); use=Pulse.Lib.Swap.Spec.fst(492,4-492,58)
      (=
       (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
        ZFuel
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x0)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
        @x5
        @x3)
       (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
        ZFuel
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x0)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
        @x6
        @x4)))
     ;; def=Pulse.Lib.Swap.Spec.fst(494,11-497,3); use=Pulse.Lib.Swap.Spec.fst(494,11-497,3)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(495,4-495,12); use=Pulse.Lib.Swap.Spec.fst(495,4-495,12)
      (= @x3 @x4)
      ;; def=Pulse.Lib.Swap.Spec.fst(496,4-496,12); use=Pulse.Lib.Swap.Spec.fst(496,4-496,12)
      (= @x5 @x6)))
    :pattern
     ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
       ZFuel
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to @x0)
       (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
       @x5
       @x3)
      (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
       ZFuel
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to @x0)
       (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
       @x6
       @x4)
      (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid lemma_Pulse.Lib.Swap.Spec.jump_iter_inj))
  :named lemma_Pulse.Lib.Swap.Spec.jump_iter_inj))
; Lemma: Pulse.Lib.Swap.Spec.jump_jump_iter_pred_q
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump_jump_iter_pred_q; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.bezout @x0 @x1))
      (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x0))
      (HasType
       @x4
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2)))
      ;; def=Pulse.Lib.Swap.Spec.fst(585,12-587,3); use=Pulse.Lib.Swap.Spec.fst(585,12-587,3)
      (=
       @x4
       (Prims.op_Subtraction (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x2) (BoxInt 1))))
     ;; def=Pulse.Lib.Swap.Spec.fst(588,11-590,3); use=Pulse.Lib.Swap.Spec.fst(588,11-590,3)
     (=
      (Pulse.Lib.Swap.Spec.jump
       @x0
       @x1
       (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
        ZFuel
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x0)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
        @x4
        @x3))
      @x3))
    :pattern
     ((Pulse.Lib.Swap.Spec.jump
       @x0
       @x1
       (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented
        ZFuel
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x0)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1)
        @x4
        @x3))
      (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid lemma_Pulse.Lib.Swap.Spec.jump_jump_iter_pred_q))
  :named lemma_Pulse.Lib.Swap.Spec.jump_jump_iter_pred_q))
; Lemma: Pulse.Lib.Swap.Spec.lemma_div_nat
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.lemma_div_nat; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.pos))
     ;; def=Pulse.Lib.Swap.Spec.fst(32,2-32,14); use=Pulse.Lib.Swap.Spec.fst(32,2-32,14)
     (>= (BoxInt_proj_0 (Prims.op_Division @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((Prims.op_Division @x0 @x1))
    :qid lemma_Pulse.Lib.Swap.Spec.lemma_div_nat))
  :named lemma_Pulse.Lib.Swap.Spec.lemma_div_nat))
; Lemma: Pulse.Lib.Swap.Spec.lemma_mod_lt
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.lemma_mod_lt; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     ;; def=Pulse.Lib.Swap.Spec.fst(9,20-9,35); use=Pulse.Lib.Swap.Spec.fst(9,20-9,35)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(9,20-9,26); use=Pulse.Lib.Swap.Spec.fst(9,20-9,26)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (Prims.op_Modulus @x0 @x1)))
      ;; def=Pulse.Lib.Swap.Spec.fst(9,30-9,35); use=Pulse.Lib.Swap.Spec.fst(9,30-9,35)
      (< (BoxInt_proj_0 (Prims.op_Modulus @x0 @x1)) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid lemma_Pulse.Lib.Swap.Spec.lemma_mod_lt))
  :named lemma_Pulse.Lib.Swap.Spec.lemma_mod_lt))
; Lemma: Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat; Namespace Pulse.Lib.Swap.Spec
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
     ;; def=Pulse.Lib.Swap.Spec.fst(16,2-16,14); use=Pulse.Lib.Swap.Spec.fst(16,2-16,14)
     (>= (BoxInt_proj_0 (Prims.op_Star @x0 @x1)) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid lemma_Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat))
  :named lemma_Pulse.Lib.Swap.Spec.lemma_mul_nat_nat_is_nat))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(73,2-73,3); use=Pulse.Lib.Swap.Spec.fst(73,2-73,3)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@d @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(75,2-75,5); use=Pulse.Lib.Swap.Spec.fst(75,2-75,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(74,2-74,5); use=Pulse.Lib.Swap.Spec.fst(74,2-74,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(77,2-77,5); use=Pulse.Lib.Swap.Spec.fst(77,2-77,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(76,2-76,5); use=Pulse.Lib.Swap.Spec.fst(76,2-76,5)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0)
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n @x0))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0))
    :qid proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
  :named proj_equation_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@d (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@d))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_l))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@q_n))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_l))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n (Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((Pulse.Lib.Swap.Spec.Mkbezout_t @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
  :named projection_inverse_Pulse.Lib.Swap.Spec.Mkbezout_t_@u_n))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(104,2-104,37); use=Pulse.Lib.Swap.Spec.fst(104,2-104,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Swap.Spec.bezout_t)
      ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(104,17-104,34)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(104,17-104,34); use=Pulse.Lib.Swap.Spec.fst(104,17-104,34)
       (Pulse.Lib.Swap.Spec.bezout_prop @x2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
  :named refinement_interpretation_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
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
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(104,2-104,37); use=Pulse.Lib.Swap.Spec.fst(104,2-104,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_763fc226cd7e5ac41e323fb686f29adf @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
  :named refinement_kinding_Tm_refine_763fc226cd7e5ac41e323fb686f29adf))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_t; Namespace Pulse.Lib.Swap.Spec; Name Pulse.Lib.Swap.Spec.Mkbezout_t; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(72,5-72,13); use=Pulse.Lib.Swap.Spec.fst(72,5-72,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
      Pulse.Lib.Swap.Spec.bezout_t)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Swap.Spec.Mkbezout_t @x1 @x2 @x3 @x4 @x5)
       Pulse.Lib.Swap.Spec.bezout_t))
    :qid subterm_ordering_Pulse.Lib.Swap.Spec.Mkbezout_t))
  :named subterm_ordering_Pulse.Lib.Swap.Spec.Mkbezout_t))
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
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x2 @u1))
      (HasType @x4 Prims.nat)
      (HasType @x5 @x2))
     (HasType (Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5) @x2))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Swap.Spec.iter_fun.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x2)
     (Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x0) @x1) @x2))
    :qid token_correspondence_Pulse.Lib.Swap.Spec.jump))
  :named token_correspondence_Pulse.Lib.Swap.Spec.jump))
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
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(73,2-73,3); use=Pulse.Lib.Swap.Spec.fst(73,2-73,3)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0) Prims.pos))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(75,2-75,5); use=Pulse.Lib.Swap.Spec.fst(75,2-75,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0) Prims.nat))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_l))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(74,2-74,5); use=Pulse.Lib.Swap.Spec.fst(74,2-74,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0) Prims.nat))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(77,2-77,5); use=Pulse.Lib.Swap.Spec.fst(77,2-77,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0) Prims.int))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_l))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(76,2-76,5); use=Pulse.Lib.Swap.Spec.fst(76,2-76,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Swap.Spec.bezout_t)
     (HasType (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0) Prims.int))
    :pattern ((Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n @x0))
    :qid typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n))
  :named typing_Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__u_n))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_post; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(594,4-594,19); use=Pulse.Lib.Swap.Spec.fst(594,4-594,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 Prims.nat)
      (HasType @x5 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (Pulse.Lib.Swap.Spec.array_swap_post @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_post @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.Swap.Spec.array_swap_post))
  :named typing_Pulse.Lib.Swap.Spec.array_swap_post))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(100,4-100,10); use=Pulse.Lib.Swap.Spec.fst(100,4-100,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat))
     (HasType (Pulse.Lib.Swap.Spec.bezout @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Swap.Spec.bezout @x0 @x1))
    :qid typing_Pulse.Lib.Swap.Spec.bezout))
  :named typing_Pulse.Lib.Swap.Spec.bezout))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(93,4-93,15); use=Pulse.Lib.Swap.Spec.fst(93,4-93,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.nat) (HasType @x1 Prims.nat) (HasType @x2 Pulse.Lib.Swap.Spec.bezout_t))
     (HasType (Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2) Prims.prop))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Swap.Spec.bezout_prop))
  :named typing_Pulse.Lib.Swap.Spec.bezout_prop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.bezout_prop'; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(80,4-80,16); use=Pulse.Lib.Swap.Spec.fst(80,4-80,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      (HasType @x2 Prims.pos)
      (HasType @x3 Prims.nat)
      (HasType @x4 Prims.nat)
      (HasType @x5 Prims.int)
      (HasType @x6 Prims.int))
     (HasType (Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6) Prims.prop))
    :pattern ((Pulse.Lib.Swap.Spec.bezout_prop_ @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Lib.Swap.Spec.bezout_prop_))
  :named typing_Pulse.Lib.Swap.Spec.bezout_prop_))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.iter_fun; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(178,8-178,16); use=Pulse.Lib.Swap.Spec.fst(178,8-178,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_ghost_arrow_3d39c4d934c68bd56a39c4a6e68d1061 @x1 @u0))
      (HasType @x3 Prims.nat)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((Pulse.Lib.Swap.Spec.iter_fun @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Swap.Spec.iter_fun))
  :named typing_Pulse.Lib.Swap.Spec.iter_fun))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.jump; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(191,4-191,8); use=Pulse.Lib.Swap.Spec.fst(191,4-191,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 Prims.nat)
      (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
     (HasType (Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2) (Pulse.Lib.Swap.Spec.nat_up_to @x0)))
    :pattern ((Pulse.Lib.Swap.Spec.jump @x0 @x1 @x2))
    :qid typing_Pulse.Lib.Swap.Spec.jump))
  :named typing_Pulse.Lib.Swap.Spec.jump))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.nat_up_to; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(189,4-189,13); use=Pulse.Lib.Swap.Spec.fst(189,4-189,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (Pulse.Lib.Swap.Spec.nat_up_to @x0) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Swap.Spec.nat_up_to @x0))
    :qid typing_Pulse.Lib.Swap.Spec.nat_up_to))
  :named typing_Pulse.Lib.Swap.Spec.nat_up_to))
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
(declare-fun uu___923 () Universe)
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
; x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee (Term) Term)
; kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1))
     ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
        (HasType (ApplyTT @x0 @x2) (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
       :pattern ((ApplyTT @x0 @x2))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))







; j: nat_up_to bz.q_n -> Prims.GTot prop
(declare-fun Tm_arrow_eee5d242a46344558280f128d10abb05 (Term) Term)
; kinding_Tm_arrow_eee5d242a46344558280f128d10abb05
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(622,18-622,34); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named kinding_Tm_arrow_eee5d242a46344558280f128d10abb05))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(622,18-622,34); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_eee5d242a46344558280f128d10abb05))
; interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(622,18-622,34); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(622,18-622,34); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x1)))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05))
(declare-fun
 Tm_abs_cd981ea1ded5f040e10293c7bda53af1
 (Term Term Universe Term Term Term Term Term)
 Term)
; typing_Tm_abs_cd981ea1ded5f040e10293c7bda53af1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(622,6-626,6); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_cd981ea1ded5f040e10293c7bda53af1 @x0 @x1 @u2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0))
    :pattern ((Tm_abs_cd981ea1ded5f040e10293c7bda53af1 @x0 @x1 @u2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_cd981ea1ded5f040e10293c7bda53af1))
  :named typing_Tm_abs_cd981ea1ded5f040e10293c7bda53af1))
; interpretation_Tm_abs_cd981ea1ded5f040e10293c7bda53af1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(622,6-626,6); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_cd981ea1ded5f040e10293c7bda53af1 @x1 @x2 @u3 @x4 @x5 @x6 @x7 @x8) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x2 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x1)))
      (Prims.eq2
       @u3
       @x4
       (FStar.Seq.Base.index
        @u3
        @x4
        @x5
        (Pulse.Lib.Swap.Spec.iter_fun
         U_zero
         (Pulse.Lib.Swap.Spec.nat_up_to @x6)
         (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x6) @x7)
         @x0
         @x2))
       (FStar.Seq.Base.index
        @u3
        @x4
        @x8
        (Pulse.Lib.Swap.Spec.jump
         @x6
         @x7
         (Pulse.Lib.Swap.Spec.iter_fun
          U_zero
          (Pulse.Lib.Swap.Spec.nat_up_to @x6)
          (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x6) @x7)
          @x0
          @x2))))))
    :pattern
     ((ApplyTT (Tm_abs_cd981ea1ded5f040e10293c7bda53af1 @x1 @x2 @u3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_cd981ea1ded5f040e10293c7bda53af1))
  :named interpretation_Tm_abs_cd981ea1ded5f040e10293c7bda53af1))


; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(622,6-626,6); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
       (Tm_abs_cd981ea1ded5f040e10293c7bda53af1 @x0 @x1 @u2 @x3 @x4 @x5 @x6 @x7)))
     ;; def=Pulse.Lib.Swap.Spec.fst(622,6-626,6); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
     (forall ((@x8 Term))
      (! (implies
        (and
         (HasType
          @x8
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0)))
         ;; def=Pulse.Lib.Swap.Spec.fst(623,8-623,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
         (<
          (BoxInt_proj_0 @x1)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))))
        ;; def=Pulse.Lib.Swap.Spec.fst(625,8-625,54); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
        (=
         (FStar.Seq.Base.index
          @u2
          @x3
          @x4
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x5)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x5) @x6)
           @x8
           @x1))
         (FStar.Seq.Base.index
          @u2
          @x3
          @x7
          (Pulse.Lib.Swap.Spec.jump
           @x5
           @x6
           (Pulse.Lib.Swap.Spec.iter_fun
            U_zero
            (Pulse.Lib.Swap.Spec.nat_up_to @x5)
            (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x5) @x6)
            @x8
            @x1)))))
       :qid l_quant_interp_9b0afd9363565371d9897002d9ba6284.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
        (Tm_abs_cd981ea1ded5f040e10293c7bda53af1 @x0 @x1 @u2 @x3 @x4 @x5 @x6 @x7))))
    :qid l_quant_interp_9b0afd9363565371d9897002d9ba6284))
  :named l_quant_interp_9b0afd9363565371d9897002d9ba6284))
; i': nat_up_to bz.d -> Prims.GTot prop
(declare-fun Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 (Term) Term)
; kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(621,17-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(621,17-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
; interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(621,17-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(621,17-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x1)))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
(declare-fun Tm_abs_e560058815de27a93ff38f6f5852d263 (Term Universe Term Term Term Term Term) Term)
; typing_Tm_abs_e560058815de27a93ff38f6f5852d263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(621,4-626,7); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_e560058815de27a93ff38f6f5852d263 @x0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0))
    :pattern ((Tm_abs_e560058815de27a93ff38f6f5852d263 @x0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_e560058815de27a93ff38f6f5852d263))
  :named typing_Tm_abs_e560058815de27a93ff38f6f5852d263))
; interpretation_Tm_abs_e560058815de27a93ff38f6f5852d263
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(621,4-626,7); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_e560058815de27a93ff38f6f5852d263 @x1 @u2 @x3 @x4 @x5 @x6 @x7) @x0)
     (Prims.l_Forall
      U_zero
      (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x1))
      (Tm_abs_cd981ea1ded5f040e10293c7bda53af1 @x1 @x0 @u2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((ApplyTT (Tm_abs_e560058815de27a93ff38f6f5852d263 @x1 @u2 @x3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_e560058815de27a93ff38f6f5852d263))
  :named interpretation_Tm_abs_e560058815de27a93ff38f6f5852d263))


; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(621,4-626,7); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
       (Tm_abs_e560058815de27a93ff38f6f5852d263 @x0 @u1 @x2 @x3 @x4 @x5 @x6)))
     ;; def=Pulse.Lib.Swap.Spec.fst(621,4-626,7); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
     (forall ((@x7 Term))
      (! (implies
        (HasType
         @x7
         (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0)))
        ;; def=Pulse.Lib.Swap.Spec.fst(622,6-626,6); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
        (forall ((@x8 Term))
         (! (implies
           (and
            (HasType
             @x8
             (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0)))
            ;; def=Pulse.Lib.Swap.Spec.fst(623,8-623,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
            (<
             (BoxInt_proj_0 @x7)
             (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))))
           ;; def=Pulse.Lib.Swap.Spec.fst(625,8-625,54); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (=
            (FStar.Seq.Base.index
             @u1
             @x2
             @x3
             (Pulse.Lib.Swap.Spec.iter_fun
              U_zero
              (Pulse.Lib.Swap.Spec.nat_up_to @x4)
              (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
              @x8
              @x7))
            (FStar.Seq.Base.index
             @u1
             @x2
             @x6
             (Pulse.Lib.Swap.Spec.jump
              @x4
              @x5
              (Pulse.Lib.Swap.Spec.iter_fun
               U_zero
               (Pulse.Lib.Swap.Spec.nat_up_to @x4)
               (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
               @x8
               @x7)))))
          :qid l_quant_interp_6a09072b6eab2424d0b77e27e99f5f2c.2)))
       :qid l_quant_interp_6a09072b6eab2424d0b77e27e99f5f2c.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
        (Tm_abs_e560058815de27a93ff38f6f5852d263 @x0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_6a09072b6eab2424d0b77e27e99f5f2c))
  :named l_quant_interp_6a09072b6eab2424d0b77e27e99f5f2c))
; _: nat_up_to n -> prop
(declare-fun Tm_arrow_d004c5260bd589248b833b19369763d2 (Term) Term)
; kinding_Tm_arrow_d004c5260bd589248b833b19369763d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(536,8-536,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named kinding_Tm_arrow_d004c5260bd589248b833b19369763d2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(536,8-536,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_d004c5260bd589248b833b19369763d2))
; interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(536,8-536,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(536,8-536,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_d004c5260bd589248b833b19369763d2))
(declare-fun Tm_refine_0a97ec597503a34a31989c19cb796b99 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(537,2-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0a97ec597503a34a31989c19cb796b99 @x0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a97ec597503a34a31989c19cb796b99 @x0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a97ec597503a34a31989c19cb796b99))
  :named refinement_kinding_Tm_refine_0a97ec597503a34a31989c19cb796b99))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(537,2-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a97ec597503a34a31989c19cb796b99 @x2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 Prims.unit)
           ;; def=Pulse.Lib.Swap.Spec.fst(538,2-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (=
            (Pulse.Lib.Swap.Spec.jump @x2 @x3 @x4)
            (let ((@lb6 (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x4 @x3) @x2)))
             (ite
              (= @lb6 (BoxBool true))
              (Prims.op_Subtraction @x4 (Prims.op_Subtraction @x2 @x3))
              (Prims.op_Addition @x4 @x3)))))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (= @x5 @x1)))
         :qid refinement_interpretation_Tm_refine_0a97ec597503a34a31989c19cb796b99.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a97ec597503a34a31989c19cb796b99 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0a97ec597503a34a31989c19cb796b99))
  :named refinement_interpretation_Tm_refine_0a97ec597503a34a31989c19cb796b99))
; haseq for Tm_refine_0a97ec597503a34a31989c19cb796b99
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(537,2-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a97ec597503a34a31989c19cb796b99 @x0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a97ec597503a34a31989c19cb796b99 @x0 @x1 @x2))))
    :qid haseqTm_refine_0a97ec597503a34a31989c19cb796b99))
  :named haseqTm_refine_0a97ec597503a34a31989c19cb796b99))
; idx: nat_up_to n   -> Lemma     (ensures       jump n l idx ==       (match idx + l >= n with         | true -> idx - (n - l)         | _ -> idx + l))
(declare-fun Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 (Term Term) Term)
; kinding_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(536,8-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 @x0 @x1) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506))
  :named kinding_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(536,8-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 @x2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 @x2 @x3)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506))
; interpretation_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(536,8-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 @x1 @x2))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(536,8-538,69); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
         (HasType (ApplyTT @x0 @x3) (Tm_refine_0a97ec597503a34a31989c19cb796b99 @x1 @x2 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 @x1 @x2)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506))




(declare-fun Tm_abs_83a4a2ceeacbc3bb715595e446537ad0 (Term Universe Term Term Term Term) Term)
; typing_Tm_abs_83a4a2ceeacbc3bb715595e446537ad0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(636,4-636,50); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_83a4a2ceeacbc3bb715595e446537ad0 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0))
    :pattern ((Tm_abs_83a4a2ceeacbc3bb715595e446537ad0 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_83a4a2ceeacbc3bb715595e446537ad0))
  :named typing_Tm_abs_83a4a2ceeacbc3bb715595e446537ad0))
; interpretation_Tm_abs_83a4a2ceeacbc3bb715595e446537ad0
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(636,4-636,50); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_83a4a2ceeacbc3bb715595e446537ad0 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.eq2
      @u2
      @x3
      (FStar.Seq.Base.index @u2 @x3 @x4 @x0)
      (FStar.Seq.Base.index @u2 @x3 @x5 (Pulse.Lib.Swap.Spec.jump @x1 @x6 @x0))))
    :pattern ((ApplyTT (Tm_abs_83a4a2ceeacbc3bb715595e446537ad0 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_83a4a2ceeacbc3bb715595e446537ad0))
  :named interpretation_Tm_abs_83a4a2ceeacbc3bb715595e446537ad0))

(declare-fun Tm_abs_0f203351d838e599d36071c38fe80540 (Term Term) Term)
; typing_Tm_abs_0f203351d838e599d36071c38fe80540
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(538,2-538,69); use=Pulse.Lib.Swap.Spec.fst(632,26-632,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_0f203351d838e599d36071c38fe80540 @x0 @x1)
     (Tm_arrow_d004c5260bd589248b833b19369763d2 @x0))
    :pattern ((Tm_abs_0f203351d838e599d36071c38fe80540 @x0 @x1))
    :qid typing_Tm_abs_0f203351d838e599d36071c38fe80540))
  :named typing_Tm_abs_0f203351d838e599d36071c38fe80540))
; interpretation_Tm_abs_0f203351d838e599d36071c38fe80540
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(538,2-538,69); use=Pulse.Lib.Swap.Spec.fst(632,26-632,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0f203351d838e599d36071c38fe80540 @x1 @x2) @x0)
     (Prims.eq2
      U_zero
      Prims.int
      (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x0)
      (let ((@lb3 (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x0 @x2) @x1)))
       (ite
        (= @lb3 (BoxBool true))
        (Prims.op_Subtraction @x0 (Prims.op_Subtraction @x1 @x2))
        (Prims.op_Addition @x0 @x2)))))
    :pattern ((ApplyTT (Tm_abs_0f203351d838e599d36071c38fe80540 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_0f203351d838e599d36071c38fe80540))
  :named interpretation_Tm_abs_0f203351d838e599d36071c38fe80540))


; Encoding query formula : forall (t: Type)
;   (n: Prims.nat)
;   (l: Prims.nat)
;   (bz: Pulse.Lib.Swap.Spec.bezout n l)
;   (s0: FStar.Seq.Base.seq t)
;   (s: FStar.Seq.Base.seq t).
;   (n == FStar.Seq.Base.length s0 /\ n == FStar.Seq.Base.length s /\ 0 < l /\ l < n ==>
;     (forall (any_result: Prims.pos).
;         bz.d == any_result ==>
;         (bz.d > 0 ==> bz.d >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == bz.d ==>
;             bz.d == return_val ==>
;             (forall (any_result: Type0).
;                 Pulse.Lib.Swap.Spec.nat_up_to bz.d == any_result ==>
;                 (forall (any_result: Prims.pos). bz.d == any_result ==> bz.d > 0 ==> bz.d >= 0) /\
;                 (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d)
;                     (j: Pulse.Lib.Swap.Spec.nat_up_to bz.q_n).
;                     i' < bz.d ==>
;                     (n >= 0 ==> n > 0) /\
;                     (forall (any_result: Prims.nat).
;                         n == any_result ==>
;                         (forall (any_result:
;                             (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                 -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                             Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;                             (i' < bz.d ==> i' < n) /\
;                             (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                                 i' == any_result ==>
;                                 (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                     Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j i' ==
;                                     any_result ==>
;                                     (any_result < n ==> any_result < FStar.Seq.Base.length s) /\
;                                     (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                         any_result == any_result ==>
;                                         (forall (any_result: t).
;                                             FStar.Seq.Base.index s any_result == any_result ==>
;                                             (n >= 0 ==> n > 0) /\
;                                             (forall (any_result: Prims.nat).
;                                                 n == any_result ==>
;                                                 (forall (any_result:
;                                                     Pulse.Lib.Swap.Spec.nat_up_to n).
;                                                     Pulse.Lib.Swap.Spec.jump n l any_result ==
;                                                     any_result ==>
;                                                     Pulse.Lib.Swap.Spec.jump n l any_result < n ==>
;                                                     Pulse.Lib.Swap.Spec.jump n l any_result <
;                                                     FStar.Seq.Base.length s0))))))))))))) /\
;   (forall (any_result: Prims.prop).
;       (n == FStar.Seq.Base.length s0) /\ (n == FStar.Seq.Base.length s) /\ (0 < l) /\ (l < n) /\
;       (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d) (j: Pulse.Lib.Swap.Spec.nat_up_to bz.q_n).
;           i' < bz.d ==>
;           FStar.Seq.Base.index s (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j i') ==
;           FStar.Seq.Base.index s0
;             (Pulse.Lib.Swap.Spec.jump n
;                 l
;                 (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j i'))) ==
;       any_result ==>
;       n == FStar.Seq.Base.length s0 /\ n == FStar.Seq.Base.length s /\ 0 < l /\ l < n ==>
;       (forall (any_result: Prims.pos).
;           bz.d == any_result ==>
;           (bz.d > 0 ==> bz.d >= 0) /\
;           (forall (return_val: Prims.nat).
;               return_val == bz.d ==>
;               bz.d == return_val ==>
;               (forall (any_result: Type0).
;                   Pulse.Lib.Swap.Spec.nat_up_to bz.d == any_result ==>
;                   (forall (any_result: Prims.pos). bz.d == any_result ==> bz.d > 0 ==> bz.d >= 0) /\
;                   (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d)
;                       (j: Pulse.Lib.Swap.Spec.nat_up_to bz.q_n).
;                       i' < bz.d ==>
;                       (n >= 0 ==> n > 0) /\
;                       (forall (any_result: Prims.nat).
;                           n == any_result ==>
;                           (forall (any_result:
;                               (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                   -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                               Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;                               (i' < bz.d ==> i' < n) /\
;                               (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                                   i' == any_result ==>
;                                   (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l)
;                                         j
;                                         i' ==
;                                       any_result ==>
;                                       (any_result < n ==> any_result < FStar.Seq.Base.length s) /\
;                                       (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                           any_result == any_result ==>
;                                           (forall (any_result: t).
;                                               FStar.Seq.Base.index s any_result == any_result ==>
;                                               (n >= 0 ==> n > 0) /\
;                                               (forall (any_result: Prims.nat).
;                                                   n == any_result ==>
;                                                   (forall (any_result:
;                                                       Pulse.Lib.Swap.Spec.nat_up_to n).
;                                                       Pulse.Lib.Swap.Spec.jump n l any_result ==
;                                                       any_result ==>
;                                                       Pulse.Lib.Swap.Spec.jump n l any_result < n ==>
;                                                       Pulse.Lib.Swap.Spec.jump n l any_result <
;                                                       FStar.Seq.Base.length s0))))))))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       n == FStar.Seq.Base.length s0 /\ n == FStar.Seq.Base.length s /\ 0 < l /\ l < n /\
;       (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d) (j: Pulse.Lib.Swap.Spec.nat_up_to bz.q_n).
;           i' < bz.d ==>
;           FStar.Seq.Base.index s (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j i') ==
;           FStar.Seq.Base.index s0
;             (Pulse.Lib.Swap.Spec.jump n
;                 l
;                 (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j i'))) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Swap.Spec.array_swap_post s0 n l s ==> p pure_result) ==>
;       (forall (idx: Pulse.Lib.Swap.Spec.nat_up_to n).
;           (* - Could not prove post-condition *) n >= 0 ==> n > 0) /\
;       (forall (any_result: (_: Pulse.Lib.Swap.Spec.nat_up_to n -> Prims.prop)).
;           (fun idx ->
;               Pulse.Lib.Swap.Spec.jump n l idx ==
;               (match idx + l >= n with
;                 | true -> idx - (n - l)
;                 | _ -> idx + l)) ==
;           any_result ==>
;           (n >= 0 ==> n > 0) /\
;           (forall (any_result: Prims.nat).
;               n == any_result ==>
;               l < n /\
;               (forall (any_result: Prims.unit)
;                   (any_result:
;                   (idx: Pulse.Lib.Swap.Spec.nat_up_to n
;                       -> FStar.Pervasives.Lemma
;                         (ensures
;                           Pulse.Lib.Swap.Spec.jump n l idx ==
;                           (match idx + l >= n with
;                             | true -> idx - (n - l)
;                             | _ -> idx + l))))
;                   (pure_result: Prims.unit).
;                   (forall (x: Pulse.Lib.Swap.Spec.nat_up_to n).
;                       Pulse.Lib.Swap.Spec.jump n l x ==
;                       (match x + l >= n with
;                         | true -> x - (n - l)
;                         | _ -> x + l)) ==>
;                   (forall (idx: Pulse.Lib.Swap.Spec.nat_up_to n).
;                       (* - Could not prove post-condition *)
;                       (idx < n ==> idx < FStar.Seq.Base.length s) /\
;                       (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                           idx == any_result ==>
;                           (forall (any_result: t).
;                               FStar.Seq.Base.index s idx == any_result ==>
;                               (n >= 0 ==> n > 0) /\
;                               (forall (any_result: Prims.nat).
;                                   n == any_result ==>
;                                   (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                       Pulse.Lib.Swap.Spec.jump n l idx == any_result ==>
;                                       Pulse.Lib.Swap.Spec.jump n l idx < n ==>
;                                       Pulse.Lib.Swap.Spec.jump n l idx < FStar.Seq.Base.length s0)))
;                       )) /\
;                   (forall (any_result: (idx: Pulse.Lib.Swap.Spec.nat_up_to n -> Prims.prop)).
;                       (fun idx ->
;                           FStar.Seq.Base.index s idx ==
;                           FStar.Seq.Base.index s0 (Pulse.Lib.Swap.Spec.jump n l idx)
;                           <:
;                           Prims.prop) ==
;                       any_result ==>
;                       (n >= 0 ==> n > 0) /\
;                       (forall (any_result: Prims.nat).
;                           n == any_result ==>
;                           (forall (i: Pulse.Lib.Swap.Spec.nat_up_to bz.d)
;                               (k: Pulse.Lib.Swap.Spec.nat_up_to bz.q_n).
;                               FStar.Seq.Base.index s
;                                 (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k i) ==
;                               FStar.Seq.Base.index s0
;                                 (Pulse.Lib.Swap.Spec.jump n
;                                     l
;                                     (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) k i
;                                     ))
;                               <:
;                               Prims.prop) /\
;                           (forall (pure_result: Prims.unit).
;                               (forall (x: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                   FStar.Seq.Base.index s x ==
;                                   FStar.Seq.Base.index s0 (Pulse.Lib.Swap.Spec.jump n l x)
;                                   <:
;                                   Prims.prop) ==>
;                               p pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let array_as_ring_buffer_swap’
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
       (HasType @x0 (Tm_type uu___923))
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 (Pulse.Lib.Swap.Spec.bezout @x1 @x2))
       (HasType @x4 (FStar.Seq.Base.seq uu___923 @x0))
       (HasType @x5 (FStar.Seq.Base.seq uu___923 @x0)))
      ;; def=Prims.fst(373,4-427,89); use=Prims.fst(398,19-398,32)
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Spec.fst(617,4-620,9); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
        (and
         ;; def=Pulse.Lib.Swap.Spec.fst(617,4-617,22); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
         (= @x1 (FStar.Seq.Base.length uu___923 @x0 @x4))
         ;; def=Pulse.Lib.Swap.Spec.fst(618,4-618,21); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
         (= @x1 (FStar.Seq.Base.length uu___923 @x0 @x5))
         ;; def=Pulse.Lib.Swap.Spec.fst(619,4-619,9); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
         (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x2))
         ;; def=Pulse.Lib.Swap.Spec.fst(620,4-620,9); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
         (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
        (forall ((@x6 Term))
         (! (implies
           (and
            (HasType @x6 Prims.pos)
            ;; def=Pulse.Lib.Swap.Spec.fst(189,18-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
            (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x6))
           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
             (>
              (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(621,27-621,31)
             (or
              label_1
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
              (>=
               (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
               (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
            (forall ((@x7 Term))
             (! (implies
               (and
                (HasType @x7 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                (= @x7 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                ;; def=Pulse.Lib.Swap.Spec.fst(189,15-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x7))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 (Tm_type U_zero))
                   ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                   (=
                    (Pulse.Lib.Swap.Spec.nat_up_to
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                    @x8))
                  ;; def=Pulse.Lib.Swap.Spec.fst(616,12-627,3); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                  (and
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Prims.pos)
                       ;; def=Pulse.Lib.Swap.Spec.fst(189,18-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                       (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x9)
                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                       (>
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                        (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(621,27-621,31)
                      (or
                       label_2
                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                       (>=
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                        (BoxInt_proj_0 (BoxInt 0)))))
                     :qid @query.4))
                   ;; def=Pulse.Lib.Swap.Spec.fst(616,12-627,3); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                   (forall ((@x9 Term) (@x10 Term))
                    (! (implies
                      (and
                       (HasType
                        @x9
                        (Pulse.Lib.Swap.Spec.nat_up_to
                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                       (HasType
                        @x10
                        (Pulse.Lib.Swap.Spec.nat_up_to
                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3)))
                       ;; def=Pulse.Lib.Swap.Spec.fst(623,8-623,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                       (<
                        (BoxInt_proj_0 @x9)
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                      (and
                       (implies
                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                        (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(624,48-624,49)
                        (or
                         label_3
                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                         (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType @x11 Prims.nat)
                           ;; def=Pulse.Lib.Swap.Spec.fst(192,3-610,4); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                           (= @x1 @x11))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1))
                              ;; def=Pulse.Lib.Swap.Spec.fst(180,3-624,52); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                              (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2) @x12))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                             (and
                              (implies
                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                               (<
                                (BoxInt_proj_0 @x9)
                                (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(624,55-624,57)
                               (or
                                label_4
                                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                (< (BoxInt_proj_0 @x9) (BoxInt_proj_0 @x1))))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                              (forall ((@x13 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x13
                                   (Pulse.Lib.Swap.Spec.nat_up_to
                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                                  ;; def=Pulse.Lib.Swap.Spec.fst(182,3-621,15); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                  (= @x9 @x13))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                     ;; def=Pulse.Lib.Swap.Spec.fst(624,12-624,57); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                     (=
                                      (Pulse.Lib.Swap.Spec.iter_fun
                                       U_zero
                                       (Pulse.Lib.Swap.Spec.nat_up_to @x1)
                                       (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2)
                                       @x10
                                       @x9)
                                      @x14))
                                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                    (and
                                     (implies
                                      ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                      (< (BoxInt_proj_0 @x14) (BoxInt_proj_0 @x1))
                                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(625,20-625,23)
                                      (or
                                       label_5
                                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                       (<
                                        (BoxInt_proj_0 @x14)
                                        (BoxInt_proj_0 (FStar.Seq.Base.length uu___923 @x0 @x5)))))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                         ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                         (= @x14 @x15))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                        (forall ((@x16 Term))
                                         (! (implies
                                           (and
                                            (HasType @x16 @x0)
                                            ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                            (= (FStar.Seq.Base.index uu___923 @x0 @x5 @x14) @x16))
                                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                           (and
                                            (implies
                                             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                             (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(625,46-625,47)
                                             (or
                                              label_6
                                              ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                              (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (and
                                                (HasType @x17 Prims.nat)
                                                ;; def=Pulse.Lib.Swap.Spec.fst(192,3-610,4); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                (= @x1 @x17))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                               (forall ((@x18 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x18 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                                   ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                   (= (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x14) @x18)
                                                   ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                   (<
                                                    (BoxInt_proj_0
                                                     (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x14))
                                                    (BoxInt_proj_0 @x1)))
                                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(625,40-625,54)
                                                  (or
                                                   label_7
                                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                   (<
                                                    (BoxInt_proj_0
                                                     (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x14))
                                                    (BoxInt_proj_0
                                                     (FStar.Seq.Base.length uu___923 @x0 @x4)))))
                                                 :qid @query.13)))
                                              :qid @query.12))))
                                          :qid @query.11)))
                                       :qid @query.10))))
                                   :qid @query.9)))
                                :qid @query.8))))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5))))
                 :qid @query.3)))
              :qid @query.2))))
          :qid @query.1)))
       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.prop)
           ;; def=FStar.Pervasives.fsti(112,28-112,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (=
            (Prims.l_and
             (Prims.l_and
              (Prims.l_and
               (Prims.l_and
                (Prims.eq2 U_zero Prims.nat @x1 (FStar.Seq.Base.length uu___923 @x0 @x4))
                (Prims.eq2 U_zero Prims.nat @x1 (FStar.Seq.Base.length uu___923 @x0 @x5)))
               (Prims.b2t (Prims.op_LessThan (BoxInt 0) @x2)))
              (Prims.b2t (Prims.op_LessThan @x2 @x1)))
             (Prims.l_Forall
              U_zero
              (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
              (Tm_abs_e560058815de27a93ff38f6f5852d263 @x3 uu___923 @x0 @x5 @x1 @x2 @x4)))
            @x6)
           ;; def=Pulse.Lib.Swap.Spec.fst(617,4-617,22); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (= @x1 (FStar.Seq.Base.length uu___923 @x0 @x4))
           ;; def=Pulse.Lib.Swap.Spec.fst(618,4-618,21); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (= @x1 (FStar.Seq.Base.length uu___923 @x0 @x5))
           ;; def=Pulse.Lib.Swap.Spec.fst(619,4-619,9); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x2))
           ;; def=Pulse.Lib.Swap.Spec.fst(620,4-620,9); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 Prims.pos)
              ;; def=Pulse.Lib.Swap.Spec.fst(189,18-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
              (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x7))
             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
             (and
              (implies
               ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
               (>
                (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                (BoxInt_proj_0 (BoxInt 0)))
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(615,2-615,7)
               (or
                label_8
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                (>=
                 (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                 (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                  (= @x8 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                  ;; def=Pulse.Lib.Swap.Spec.fst(189,15-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                  (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x8))
                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 (Tm_type U_zero))
                     ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                     (=
                      (Pulse.Lib.Swap.Spec.nat_up_to
                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                      @x9))
                    ;; def=Pulse.Lib.Swap.Spec.fst(615,2-615,7); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                    (and
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 Prims.pos)
                         ;; def=Pulse.Lib.Swap.Spec.fst(189,18-621,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                         (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3) @x10)
                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                         (>
                          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                          (BoxInt_proj_0 (BoxInt 0))))
                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(615,2-615,7)
                        (or
                         label_9
                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                         (>=
                          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))
                          (BoxInt_proj_0 (BoxInt 0)))))
                       :qid @query.18))
                     ;; def=Pulse.Lib.Swap.Spec.fst(615,2-615,7); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                     (forall ((@x10 Term) (@x11 Term))
                      (! (implies
                        (and
                         (HasType
                          @x10
                          (Pulse.Lib.Swap.Spec.nat_up_to
                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                         (HasType
                          @x11
                          (Pulse.Lib.Swap.Spec.nat_up_to
                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3)))
                         ;; def=Pulse.Lib.Swap.Spec.fst(623,8-623,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                         (<
                          (BoxInt_proj_0 @x10)
                          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))))
                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                        (and
                         (implies
                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                          (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(624,48-624,49)
                          (or
                           label_10
                           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                           (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                         (forall ((@x12 Term))
                          (! (implies
                            (and
                             (HasType @x12 Prims.nat)
                             ;; def=Pulse.Lib.Swap.Spec.fst(192,3-610,4); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                             (= @x1 @x12))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                            (forall ((@x13 Term))
                             (! (implies
                               (and
                                (HasType @x13 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1))
                                ;; def=Pulse.Lib.Swap.Spec.fst(180,3-624,52); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2) @x13))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                               (and
                                (implies
                                 ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                 (<
                                  (BoxInt_proj_0 @x10)
                                  (BoxInt_proj_0
                                   (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                                 ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(624,55-624,57)
                                 (or
                                  label_11
                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                  (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 @x1))))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x14
                                     (Pulse.Lib.Swap.Spec.nat_up_to
                                      (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                                    ;; def=Pulse.Lib.Swap.Spec.fst(182,3-621,15); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                    (= @x10 @x14))
                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                       ;; def=Pulse.Lib.Swap.Spec.fst(624,12-624,57); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                       (=
                                        (Pulse.Lib.Swap.Spec.iter_fun
                                         U_zero
                                         (Pulse.Lib.Swap.Spec.nat_up_to @x1)
                                         (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2)
                                         @x11
                                         @x10)
                                        @x15))
                                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                      (and
                                       (implies
                                        ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                        (< (BoxInt_proj_0 @x15) (BoxInt_proj_0 @x1))
                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(625,20-625,23)
                                        (or
                                         label_12
                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                         (<
                                          (BoxInt_proj_0 @x15)
                                          (BoxInt_proj_0 (FStar.Seq.Base.length uu___923 @x0 @x5)))))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                       (forall ((@x16 Term))
                                        (! (implies
                                          (and
                                           (HasType @x16 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                           ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                           (= @x15 @x16))
                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                          (forall ((@x17 Term))
                                           (! (implies
                                             (and
                                              (HasType @x17 @x0)
                                              ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                              (= (FStar.Seq.Base.index uu___923 @x0 @x5 @x15) @x17))
                                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                             (and
                                              (implies
                                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                               (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                               ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(625,46-625,47)
                                               (or
                                                label_13
                                                ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                              (forall ((@x18 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x18 Prims.nat)
                                                  ;; def=Pulse.Lib.Swap.Spec.fst(192,3-610,4); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                  (= @x1 @x18))
                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                 (forall ((@x19 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x19
                                                      (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                                     ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                     (= (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x15) @x19)
                                                     ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                     (<
                                                      (BoxInt_proj_0
                                                       (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x15))
                                                      (BoxInt_proj_0 @x1)))
                                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(615,2-615,7)
                                                    (or
                                                     label_14
                                                     ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                                     (<
                                                      (BoxInt_proj_0
                                                       (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x15))
                                                      (BoxInt_proj_0
                                                       (FStar.Seq.Base.length uu___923 @x0 @x4)))))
                                                   :qid @query.27)))
                                                :qid @query.26))))
                                            :qid @query.25)))
                                         :qid @query.24))))
                                     :qid @query.23)))
                                  :qid @query.22))))
                              :qid @query.21)))
                           :qid @query.20))))
                       :qid @query.19))))
                   :qid @query.17)))
                :qid @query.16))))
            :qid @query.15)))
         :qid @query.14))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Swap.Spec.fst(617,4-617,22); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (= @x1 (FStar.Seq.Base.length uu___923 @x0 @x4))
           ;; def=Pulse.Lib.Swap.Spec.fst(618,4-618,21); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (= @x1 (FStar.Seq.Base.length uu___923 @x0 @x5))
           ;; def=Pulse.Lib.Swap.Spec.fst(619,4-619,9); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x2))
           ;; def=Pulse.Lib.Swap.Spec.fst(620,4-620,9); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1))
           ;; def=Pulse.Lib.Swap.Spec.fst(621,4-626,7); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (forall ((@x7 Term))
            (! (implies
              (HasType
               @x7
               (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
              ;; def=Pulse.Lib.Swap.Spec.fst(622,6-626,6); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType
                   @x8
                   (Pulse.Lib.Swap.Spec.nat_up_to
                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3)))
                  ;; def=Pulse.Lib.Swap.Spec.fst(623,8-623,19); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                  (<
                   (BoxInt_proj_0 @x7)
                   (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3))))
                 ;; def=Pulse.Lib.Swap.Spec.fst(625,8-625,54); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                 (=
                  (FStar.Seq.Base.index
                   uu___923
                   @x0
                   @x5
                   (Pulse.Lib.Swap.Spec.iter_fun
                    U_zero
                    (Pulse.Lib.Swap.Spec.nat_up_to @x1)
                    (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2)
                    @x8
                    @x7))
                  (FStar.Seq.Base.index
                   uu___923
                   @x0
                   @x4
                   (Pulse.Lib.Swap.Spec.jump
                    @x1
                    @x2
                    (Pulse.Lib.Swap.Spec.iter_fun
                     U_zero
                     (Pulse.Lib.Swap.Spec.nat_up_to @x1)
                     (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2)
                     @x8
                     @x7)))))
                :qid @query.30)))
             :qid @query.29))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_15 (HasType @x7 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(628,11-630,3); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
               (or
                label_16
                ;; def=Pulse.Lib.Swap.Spec.fst(628,11-630,3); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                (Valid
                 ;; def=Pulse.Lib.Swap.Spec.fst(628,11-630,3); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                 (Pulse.Lib.Swap.Spec.array_swap_post uu___923 @x0 @x4 @x1 @x2 @x5))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                (ApplyTT @x6 @x7)))
             :qid @query.31)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
          (and
           ;; def=Pulse.Lib.Swap.Spec.fst(632,2-638,25); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,26-632,33)
               (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))
              ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,34-632,35)
              (or
               label_17
               ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,26-632,33)
               (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.32))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1))
               ;; def=FStar.Classical.fsti(196,30-196,31); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
               (= (Tm_abs_0f203351d838e599d36071c38fe80540 @x1 @x2) @x7))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
              (and
               (implies
                ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(632,34-632,35)
                (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,34-632,35)
                (or
                 label_18
                 ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(632,34-632,35)
                 (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
               (forall ((@x8 Term))
                (! (implies
                  (and
                   (HasType @x8 Prims.nat)
                   ;; def=Pulse.Lib.Swap.Spec.fst(533,3-610,4); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                   (= @x1 @x8))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                  (and
                   ;; def=Pulse.Lib.Swap.Spec.fst(535,14-535,21); use=Pulse.Lib.Swap.Spec.fst(632,38-632,40)
                   (or
                    label_19
                    ;; def=Pulse.Lib.Swap.Spec.fst(535,14-535,21); use=Pulse.Lib.Swap.Spec.fst(632,38-632,40)
                    (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 @x1)))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                   (forall ((@x9 Term))
                    (! (implies
                      (HasType @x9 Prims.unit)
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                      (forall ((@x10 Term))
                       (! (implies
                         (HasType @x10 (Tm_arrow_56cb6bc9aab309d178cacd0dfefcb506 @x1 @x2))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(632,12-632,24)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 Prims.unit)
                             ;; def=FStar.Classical.fsti(197,12-197,32); use=Pulse.Lib.Swap.Spec.fst(632,12-632,24)
                             (forall ((@x12 Term))
                              (! (implies
                                (HasType @x12 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                ;; def=Pulse.Lib.Swap.Spec.fst(538,2-538,69); use=Pulse.Lib.Swap.Spec.fst(632,12-632,24)
                                (=
                                 (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x12)
                                 (let
                                   ((@lb13
                                     (Prims.op_GreaterThanOrEqual (Prims.op_Addition @x12 @x2) @x1)))
                                  (ite
                                   (= @lb13 (BoxBool true))
                                   (Prims.op_Subtraction @x12 (Prims.op_Subtraction @x1 @x2))
                                   (Prims.op_Addition @x12 @x2)))))
                               :qid @query.38)))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                            (and
                             ;; def=Pulse.Lib.Swap.Spec.fst(632,2-638,25); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                             (forall ((@x12 Term))
                              (! (implies
                                (HasType @x12 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                (and
                                 (implies
                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(636,16-636,19)
                                  (< (BoxInt_proj_0 @x12) (BoxInt_proj_0 @x1))
                                  ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(636,16-636,19)
                                  (or
                                   label_20
                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(636,16-636,19)
                                   (<
                                    (BoxInt_proj_0 @x12)
                                    (BoxInt_proj_0 (FStar.Seq.Base.length uu___923 @x0 @x5)))))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                     ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                     (= @x12 @x13))
                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                    (forall ((@x14 Term))
                                     (! (implies
                                       (and
                                        (HasType @x14 @x0)
                                        ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                        (= (FStar.Seq.Base.index uu___923 @x0 @x5 @x12) @x14))
                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                       (and
                                        (implies
                                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(636,42-636,43)
                                         (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(636,42-636,43)
                                         (or
                                          label_21
                                          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(636,42-636,43)
                                          (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                        (forall ((@x15 Term))
                                         (! (implies
                                           (and
                                            (HasType @x15 Prims.nat)
                                            ;; def=Pulse.Lib.Swap.Spec.fst(192,3-610,4); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                            (= @x1 @x15))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(636,4-636,50)
                                           (forall ((@x16 Term))
                                            (! (implies
                                              (and
                                               (HasType @x16 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                               ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Swap.Spec.fst(636,27-636,50)
                                               (= (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x12) @x16)
                                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(636,36-636,50)
                                               (<
                                                (BoxInt_proj_0
                                                 (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x12))
                                                (BoxInt_proj_0 @x1)))
                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(636,36-636,50)
                                              (or
                                               label_22
                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(636,36-636,50)
                                               (<
                                                (BoxInt_proj_0
                                                 (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x12))
                                                (BoxInt_proj_0
                                                 (FStar.Seq.Base.length uu___923 @x0 @x4)))))
                                             :qid @query.43)))
                                          :qid @query.42))))
                                      :qid @query.41)))
                                   :qid @query.40))))
                               :qid @query.39))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType @x12 (Tm_arrow_d004c5260bd589248b833b19369763d2 @x1))
                                 ;; def=Pulse.Lib.Swap.Spec.fst(633,13-636,50); use=Pulse.Lib.Swap.Spec.fst(633,13-636,50)
                                 (=
                                  (Tm_abs_83a4a2ceeacbc3bb715595e446537ad0
                                   @x1
                                   uu___923
                                   @x0
                                   @x5
                                   @x4
                                   @x2)
                                  @x12))
                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                (and
                                 (implies
                                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(638,17-638,18)
                                  (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
                                  ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(638,17-638,18)
                                  (or
                                   label_23
                                   ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(638,17-638,18)
                                   (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 Prims.nat)
                                     ;; def=Pulse.Lib.Swap.Spec.fst(509,3-610,4); use=Pulse.Lib.Swap.Spec.fst(632,2-638,25)
                                     (= @x1 @x13))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                    (and
                                     ;; def=Pulse.Lib.Swap.Spec.fst(514,12-516,3); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                     (forall ((@x14 Term) (@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x14
                                          (Pulse.Lib.Swap.Spec.nat_up_to
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x3)))
                                         (HasType
                                          @x15
                                          (Pulse.Lib.Swap.Spec.nat_up_to
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3))))
                                        ;; def=Pulse.Lib.Swap.Spec.fst(636,4-636,50); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                        (or
                                         label_24
                                         ;; def=Pulse.Lib.Swap.Spec.fst(636,4-636,50); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                         (=
                                          (FStar.Seq.Base.index
                                           uu___923
                                           @x0
                                           @x5
                                           (Pulse.Lib.Swap.Spec.iter_fun
                                            U_zero
                                            (Pulse.Lib.Swap.Spec.nat_up_to @x1)
                                            (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2)
                                            @x15
                                            @x14))
                                          (FStar.Seq.Base.index
                                           uu___923
                                           @x0
                                           @x4
                                           (Pulse.Lib.Swap.Spec.jump
                                            @x1
                                            @x2
                                            (Pulse.Lib.Swap.Spec.iter_fun
                                             U_zero
                                             (Pulse.Lib.Swap.Spec.nat_up_to @x1)
                                             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x1) @x2)
                                             @x15
                                             @x14))))))
                                       :qid @query.46))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType @x14 Prims.unit)
                                         ;; def=Pulse.Lib.Swap.Spec.fst(517,11-519,3); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (HasType @x15 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
                                            ;; def=Pulse.Lib.Swap.Spec.fst(636,4-636,50); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                            (=
                                             (FStar.Seq.Base.index uu___923 @x0 @x5 @x15)
                                             (FStar.Seq.Base.index
                                              uu___923
                                              @x0
                                              @x4
                                              (Pulse.Lib.Swap.Spec.jump @x1 @x2 @x15))))
                                           :qid @query.48)))
                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                        (Valid
                                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(638,2-638,16)
                                         (ApplyTT @x6 @x14)))
                                       :qid @query.47))))
                                   :qid @query.45))))
                               :qid @query.44))))
                           :qid @query.37)))
                        :qid @query.36)))
                     :qid @query.35))))
                 :qid @query.34))))
             :qid @query.33))))
         :qid @query.28))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.array_as_ring_buffer_swap, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Tm_refine_bfee24de0a02daebc80201253b983289 (Term Term) Term)
; haseq for Tm_refine_bfee24de0a02daebc80201253b983289
;;; Fact-ids: Name FStar.Seq.Properties.seq_mem_k; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(421,39-421,62); use=FStar.Seq.Properties.fsti(421,39-421,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1))))
    :qid haseqTm_refine_bfee24de0a02daebc80201253b983289))
  :named haseqTm_refine_bfee24de0a02daebc80201253b983289))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.seq_mem_k; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(421,39-421,62); use=FStar.Seq.Properties.fsti(421,39-421,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bfee24de0a02daebc80201253b983289 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(421,45-421,61); use=FStar.Seq.Properties.fsti(421,45-421,61)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x2 @x3)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bfee24de0a02daebc80201253b983289 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bfee24de0a02daebc80201253b983289))
  :named refinement_interpretation_Tm_refine_bfee24de0a02daebc80201253b983289))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.seq_mem_k; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(421,39-421,62); use=FStar.Seq.Properties.fsti(421,39-421,62)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bfee24de0a02daebc80201253b983289))
  :named refinement_kinding_Tm_refine_bfee24de0a02daebc80201253b983289))
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
(push) ;; push{1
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
; x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee (Term) Term)
; kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1))
     ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
        (HasType (ApplyTT @x0 @x2) (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
       :pattern ((ApplyTT @x0 @x2))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))










; Encoding query formula : forall (t: Type0)
;   (s0: FStar.Seq.Base.seq t)
;   (n: Prims.nat)
;   (l: Prims.nat)
;   (bz: Pulse.Lib.Swap.Spec.bezout n l)
;   (s: FStar.Seq.Base.seq t)
;   (i: Prims.nat).
;   (* - Could not prove post-condition *)
;   (0 < l /\ l < n /\ i <= bz.d /\ n == FStar.Seq.Base.length s0 /\ n == FStar.Seq.Base.length s ==>
;     (forall (any_result: Prims.pos).
;         bz.d == any_result ==>
;         (bz.d > 0 ==> bz.d >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == bz.d ==>
;             bz.d == return_val ==>
;             (forall (any_result: Type0).
;                 Pulse.Lib.Swap.Spec.nat_up_to bz.d == any_result ==>
;                 (forall (any_result: Prims.pos). bz.d == any_result ==> bz.d > 0 ==> bz.d >= 0) /\
;                 (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                     (i' < bz.d ==> i' < FStar.Seq.Base.length s) /\
;                     (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                         i' == any_result ==>
;                         (forall (any_result: t).
;                             FStar.Seq.Base.index s i' == any_result ==>
;                             (n >= 0 ==> n > 0) /\
;                             (forall (any_result: Prims.nat).
;                                 n == any_result ==>
;                                 (forall (any_result:
;                                     (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                         -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                                     Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;                                     (i' < bz.d ==> i' < n) /\
;                                     (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                                         i' == any_result ==>
;                                         (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                             Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n
;                                                   l)
;                                               0
;                                               i' ==
;                                             any_result ==>
;                                             Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n
;                                                   l)
;                                               0
;                                               i' <
;                                             n ==>
;                                             Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n
;                                                   l)
;                                               0
;                                               i' <
;                                             FStar.Seq.Base.length s))))))))))) /\
;   (0 < l /\ l < n /\ i <= bz.d /\ n == FStar.Seq.Base.length s0 /\ n == FStar.Seq.Base.length s /\
;     (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;         FStar.Seq.Base.index s i' ==
;         FStar.Seq.Base.index s (Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) 0 i')) ==>
;     (forall (any_result: Prims.pos).
;         bz.d == any_result ==>
;         (bz.d > 0 ==> bz.d >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == bz.d ==>
;             bz.d == return_val ==>
;             (forall (any_result: Type0).
;                 Pulse.Lib.Swap.Spec.nat_up_to bz.d == any_result ==>
;                 (forall (any_result: Prims.pos). bz.d == any_result ==> bz.d > 0 ==> bz.d >= 0) /\
;                 (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d)
;                     (j: Pulse.Lib.Swap.Spec.nat_up_to bz.q_n).
;                     (n >= 0 ==> n > 0) /\
;                     (forall (any_result: Prims.nat).
;                         n == any_result ==>
;                         (forall (any_result:
;                             (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                 -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                             Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;                             (i' < bz.d ==> i' < n) /\
;                             (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                                 i' == any_result ==>
;                                 (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                     Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j i' ==
;                                     any_result ==>
;                                     (any_result < n ==> any_result < FStar.Seq.Base.length s) /\
;                                     (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                         any_result == any_result ==>
;                                         (forall (any_result: t).
;                                             FStar.Seq.Base.index s any_result == any_result ==>
;                                             (forall (k:
;                                                 Prims.pure_post (i:
;                                                     Prims.nat{i < FStar.Seq.Base.length s0})).
;                                                 (forall (x:
;                                                     i: Prims.nat{i < FStar.Seq.Base.length s0}).
;                                                     {:pattern Prims.guard_free (k x)}
;                                                     k x) ==>
;                                                 (i' < i == true ==>
;                                                   (n >= 0 ==> n > 0) /\
;                                                   (forall (any_result: Prims.nat).
;                                                       n == any_result ==>
;                                                       (forall (any_result:
;                                                           Pulse.Lib.Swap.Spec.nat_up_to n).
;                                                           Pulse.Lib.Swap.Spec.jump n l any_result ==
;                                                           any_result ==>
;                                                           Pulse.Lib.Swap.Spec.jump n l any_result <
;                                                           n ==>
;                                                           Pulse.Lib.Swap.Spec.jump n l any_result <
;                                                           FStar.Seq.Base.length s0))) /\
;                                                 (~(i' < i = true) ==>
;                                                   (forall (b: Prims.bool).
;                                                       i' < i == b ==>
;                                                       any_result < n ==>
;                                                       any_result < FStar.Seq.Base.length s0)))))))))
;                 )))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let array_swap_outer_invariant’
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
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.nat)
       (HasType @x4 (Pulse.Lib.Swap.Spec.bezout @x2 @x3))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 Prims.nat))
      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Spec.fst(644,2-648,19); use=Pulse.Lib.Swap.Spec.fst(644,2-648,19)
        (and
         ;; def=Pulse.Lib.Swap.Spec.fst(644,2-644,7); use=Pulse.Lib.Swap.Spec.fst(644,2-644,7)
         (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
         ;; def=Pulse.Lib.Swap.Spec.fst(645,2-645,7); use=Pulse.Lib.Swap.Spec.fst(645,2-645,7)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
         ;; def=Pulse.Lib.Swap.Spec.fst(646,2-646,11); use=Pulse.Lib.Swap.Spec.fst(646,2-646,11)
         (<=
          (BoxInt_proj_0 @x6)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
         ;; def=Pulse.Lib.Swap.Spec.fst(647,2-647,20); use=Pulse.Lib.Swap.Spec.fst(647,2-647,20)
         (= @x2 (FStar.Seq.Base.length U_zero @x0 @x1))
         ;; def=Pulse.Lib.Swap.Spec.fst(648,2-648,19); use=Pulse.Lib.Swap.Spec.fst(648,2-648,19)
         (= @x2 (FStar.Seq.Base.length U_zero @x0 @x5)))
        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.pos)
            ;; def=Pulse.Lib.Swap.Spec.fst(189,18-649,29); use=Pulse.Lib.Swap.Spec.fst(649,15-649,29)
            (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x7))
           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(649,25-649,29)
             (>
              (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(649,25-649,29)
             (or
              label_1
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(649,25-649,29)
              (>=
               (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
               (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
                (= @x8 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                ;; def=Pulse.Lib.Swap.Spec.fst(189,15-649,29); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
                (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x8))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 (Tm_type U_zero))
                   ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
                   (=
                    (Pulse.Lib.Swap.Spec.nat_up_to
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                    @x9))
                  ;; def=Pulse.Lib.Swap.Spec.fst(644,2-651,3); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
                  (and
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 Prims.pos)
                       ;; def=Pulse.Lib.Swap.Spec.fst(189,18-649,29); use=Pulse.Lib.Swap.Spec.fst(649,15-649,29)
                       (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x10)
                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(649,25-649,29)
                       (>
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                        (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(649,25-649,29)
                      (or
                       label_2
                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(649,25-649,29)
                       (>=
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                        (BoxInt_proj_0 (BoxInt 0)))))
                     :qid @query.4))
                   ;; def=Pulse.Lib.Swap.Spec.fst(644,2-651,3); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType
                       @x10
                       (Pulse.Lib.Swap.Spec.nat_up_to
                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                      (and
                       (implies
                        ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(650,16-650,18)
                        (<
                         (BoxInt_proj_0 @x10)
                         (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(650,16-650,18)
                        (or
                         label_3
                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(650,16-650,18)
                         (<
                          (BoxInt_proj_0 @x10)
                          (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType
                            @x11
                            (Pulse.Lib.Swap.Spec.nat_up_to
                             (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                           ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                           (= @x10 @x11))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 @x0)
                              ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                              (= (FStar.Seq.Base.index U_zero @x0 @x5 @x10) @x12))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                             (and
                              (implies
                               ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(650,68-650,69)
                               (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                               ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(650,68-650,69)
                               (or
                                label_4
                                ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(650,68-650,69)
                                (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                              (forall ((@x13 Term))
                               (! (implies
                                 (and
                                  (HasType @x13 Prims.nat)
                                  ;; def=Pulse.Lib.Swap.Spec.fst(192,3-641,32); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                                  (= @x2 @x13))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x14
                                      (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
                                     ;; def=Pulse.Lib.Swap.Spec.fst(180,3-650,75); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                                     (=
                                      (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
                                      @x14))
                                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                                    (and
                                     (implies
                                      ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(650,78-650,80)
                                      (<
                                       (BoxInt_proj_0 @x10)
                                       (BoxInt_proj_0
                                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                                      ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(650,78-650,80)
                                      (or
                                       label_5
                                       ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(650,78-650,80)
                                       (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 @x2))))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x15
                                          (Pulse.Lib.Swap.Spec.nat_up_to
                                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                                         ;; def=Pulse.Lib.Swap.Spec.fst(182,3-649,13); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                                         (= @x10 @x15))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
                                        (forall ((@x16 Term))
                                         (! (implies
                                           (and
                                            (HasType @x16 (Pulse.Lib.Swap.Spec.nat_up_to @x2))
                                            ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Swap.Spec.fst(650,26-650,81)
                                            (=
                                             (Pulse.Lib.Swap.Spec.iter_fun
                                              U_zero
                                              (Pulse.Lib.Swap.Spec.nat_up_to @x2)
                                              (ApplyTT
                                               (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2)
                                               @x3)
                                              (BoxInt 0)
                                              @x10)
                                             @x16)
                                            ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(650,34-650,81)
                                            (<
                                             (BoxInt_proj_0
                                              (Pulse.Lib.Swap.Spec.iter_fun
                                               U_zero
                                               (Pulse.Lib.Swap.Spec.nat_up_to @x2)
                                               (ApplyTT
                                                (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2)
                                                @x3)
                                               (BoxInt 0)
                                               @x10))
                                             (BoxInt_proj_0 @x2)))
                                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(650,34-650,81)
                                           (or
                                            label_6
                                            ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(650,34-650,81)
                                            (<
                                             (BoxInt_proj_0
                                              (Pulse.Lib.Swap.Spec.iter_fun
                                               U_zero
                                               (Pulse.Lib.Swap.Spec.nat_up_to @x2)
                                               (ApplyTT
                                                (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2)
                                                @x3)
                                               (BoxInt 0)
                                               @x10))
                                             (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))))
                                          :qid @query.11)))
                                       :qid @query.10))))
                                   :qid @query.9)))
                                :qid @query.8))))
                            :qid @query.7)))
                         :qid @query.6))))
                     :qid @query.5))))
                 :qid @query.3)))
              :qid @query.2))))
          :qid @query.1)))
       (implies
        ;; def=Pulse.Lib.Swap.Spec.fst(644,2-651,3); use=Pulse.Lib.Swap.Spec.fst(644,2-651,3)
        (and
         ;; def=Pulse.Lib.Swap.Spec.fst(644,2-644,7); use=Pulse.Lib.Swap.Spec.fst(644,2-644,7)
         (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
         ;; def=Pulse.Lib.Swap.Spec.fst(645,2-645,7); use=Pulse.Lib.Swap.Spec.fst(645,2-645,7)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
         ;; def=Pulse.Lib.Swap.Spec.fst(646,2-646,11); use=Pulse.Lib.Swap.Spec.fst(646,2-646,11)
         (<=
          (BoxInt_proj_0 @x6)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
         ;; def=Pulse.Lib.Swap.Spec.fst(647,2-647,20); use=Pulse.Lib.Swap.Spec.fst(647,2-647,20)
         (= @x2 (FStar.Seq.Base.length U_zero @x0 @x1))
         ;; def=Pulse.Lib.Swap.Spec.fst(648,2-648,19); use=Pulse.Lib.Swap.Spec.fst(648,2-648,19)
         (= @x2 (FStar.Seq.Base.length U_zero @x0 @x5))
         ;; def=Pulse.Lib.Swap.Spec.fst(649,2-651,3); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
         (forall ((@x7 Term))
          (! (implies
            (HasType
             @x7
             (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
            ;; def=Pulse.Lib.Swap.Spec.fst(650,4-650,81); use=Pulse.Lib.Swap.Spec.fst(650,4-650,81)
            (=
             (FStar.Seq.Base.index U_zero @x0 @x5 @x7)
             (FStar.Seq.Base.index
              U_zero
              @x0
              @x5
              (Pulse.Lib.Swap.Spec.iter_fun
               U_zero
               (Pulse.Lib.Swap.Spec.nat_up_to @x2)
               (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
               (BoxInt 0)
               @x7))))
           :qid @query.12)))
        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
        (forall ((@x7 Term))
         (! (implies
           (and
            (HasType @x7 Prims.pos)
            ;; def=Pulse.Lib.Swap.Spec.fst(189,18-652,29); use=Pulse.Lib.Swap.Spec.fst(652,15-652,29)
            (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x7))
           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(652,25-652,29)
             (>
              (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(652,25-652,29)
             (or
              label_7
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(652,25-652,29)
              (>=
               (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
               (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
                (= @x8 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                ;; def=Pulse.Lib.Swap.Spec.fst(189,15-652,29); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
                (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x8))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 (Tm_type U_zero))
                   ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
                   (=
                    (Pulse.Lib.Swap.Spec.nat_up_to
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                    @x9))
                  ;; def=Pulse.Lib.Swap.Spec.fst(644,2-656,3); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
                  (and
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(652,2-656,3)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 Prims.pos)
                       ;; def=Pulse.Lib.Swap.Spec.fst(189,18-652,29); use=Pulse.Lib.Swap.Spec.fst(652,15-652,29)
                       (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x10)
                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(652,25-652,29)
                       (>
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                        (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(652,25-652,29)
                      (or
                       label_8
                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(652,25-652,29)
                       (>=
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                        (BoxInt_proj_0 (BoxInt 0)))))
                     :qid @query.16))
                   ;; def=Pulse.Lib.Swap.Spec.fst(644,2-656,3); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
                   (forall ((@x10 Term) (@x11 Term))
                    (! (implies
                      (and
                       (HasType
                        @x10
                        (Pulse.Lib.Swap.Spec.nat_up_to
                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                       (HasType
                        @x11
                        (Pulse.Lib.Swap.Spec.nat_up_to
                         (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4))))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                      (and
                       (implies
                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(654,51-654,52)
                        (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                        ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(654,51-654,52)
                        (or
                         label_9
                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(654,51-654,52)
                         (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                       (forall ((@x12 Term))
                        (! (implies
                          (and
                           (HasType @x12 Prims.nat)
                           ;; def=Pulse.Lib.Swap.Spec.fst(192,3-641,32); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                           (= @x2 @x12))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                          (forall ((@x13 Term))
                           (! (implies
                             (and
                              (HasType @x13 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
                              ;; def=Pulse.Lib.Swap.Spec.fst(180,3-654,58); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                              (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3) @x13))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                             (and
                              (implies
                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(654,61-654,63)
                               (<
                                (BoxInt_proj_0 @x10)
                                (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(654,61-654,63)
                               (or
                                label_10
                                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(654,61-654,63)
                                (< (BoxInt_proj_0 @x10) (BoxInt_proj_0 @x2))))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                              (forall ((@x14 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x14
                                   (Pulse.Lib.Swap.Spec.nat_up_to
                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                                  ;; def=Pulse.Lib.Swap.Spec.fst(182,3-652,13); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                  (= @x10 @x14))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                 (forall ((@x15 Term))
                                  (! (implies
                                    (and
                                     (HasType @x15 (Pulse.Lib.Swap.Spec.nat_up_to @x2))
                                     ;; def=Pulse.Lib.Swap.Spec.fst(654,12-654,63); use=Pulse.Lib.Swap.Spec.fst(654,12-654,63)
                                     (=
                                      (Pulse.Lib.Swap.Spec.iter_fun
                                       U_zero
                                       (Pulse.Lib.Swap.Spec.nat_up_to @x2)
                                       (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
                                       @x11
                                       @x10)
                                      @x15))
                                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                    (and
                                     (implies
                                      ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(655,20-655,23)
                                      (< (BoxInt_proj_0 @x15) (BoxInt_proj_0 @x2))
                                      ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(655,20-655,23)
                                      (or
                                       label_11
                                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(655,20-655,23)
                                       (<
                                        (BoxInt_proj_0 @x15)
                                        (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                     (forall ((@x16 Term))
                                      (! (implies
                                        (and
                                         (HasType @x16 (Pulse.Lib.Swap.Spec.nat_up_to @x2))
                                         ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                         (= @x15 @x16))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                        (forall ((@x17 Term))
                                         (! (implies
                                           (and
                                            (HasType @x17 @x0)
                                            ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                            (= (FStar.Seq.Base.index U_zero @x0 @x5 @x15) @x17))
                                           ;; def=Pulse.Lib.Swap.Spec.fst(652,2-656,3); use=Pulse.Lib.Swap.Spec.fst(652,2-656,3)
                                           (forall ((@x18 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x18
                                                (Prims.pure_post
                                                 U_zero
                                                 (Tm_refine_bfee24de0a02daebc80201253b983289 @x0 @x1)))
                                               ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                               (forall ((@x19 Term))
                                                (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                 (Valid
                                                  ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                  (ApplyTT @x18 @x19))
                                                 :pattern ((ApplyTT @x18 @x19))
                                                 :qid @query.25)))
                                              ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                              (and
                                               (implies
                                                ;; def=Pulse.Lib.Swap.Spec.fst(655,44-655,50); use=Pulse.Lib.Swap.Spec.fst(655,44-655,50)
                                                (= (Prims.op_LessThan @x10 @x6) (BoxBool true))
                                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                (and
                                                 (implies
                                                  ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(655,62-655,63)
                                                  (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                                                  ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(655,62-655,63)
                                                  (or
                                                   label_12
                                                   ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(655,62-655,63)
                                                   (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                 (forall ((@x19 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x19 Prims.nat)
                                                     ;; def=Pulse.Lib.Swap.Spec.fst(192,3-641,32); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                     (= @x2 @x19))
                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                    (forall ((@x20 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType
                                                         @x20
                                                         (Pulse.Lib.Swap.Spec.nat_up_to @x2))
                                                        ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Swap.Spec.fst(655,31-655,72)
                                                        (=
                                                         (Pulse.Lib.Swap.Spec.jump @x2 @x3 @x15)
                                                         @x20)
                                                        ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(655,56-655,72)
                                                        (<
                                                         (BoxInt_proj_0
                                                          (Pulse.Lib.Swap.Spec.jump @x2 @x3 @x15))
                                                         (BoxInt_proj_0 @x2)))
                                                       ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(655,56-655,72)
                                                       (or
                                                        label_13
                                                        ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(655,56-655,72)
                                                        (<
                                                         (BoxInt_proj_0
                                                          (Pulse.Lib.Swap.Spec.jump @x2 @x3 @x15))
                                                         (BoxInt_proj_0
                                                          (FStar.Seq.Base.length U_zero @x0 @x1)))))
                                                      :qid @query.27)))
                                                   :qid @query.26))))
                                               (implies
                                                ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                (not
                                                 ;; def=Pulse.Lib.Swap.Spec.fst(655,44-655,50); use=Pulse.Lib.Swap.Spec.fst(655,44-655,50)
                                                 (= (Prims.op_LessThan @x10 @x6) (BoxBool true)))
                                                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
                                                (forall ((@x19 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x19 Prims.bool)
                                                    ;; def=Pulse.Lib.Swap.Spec.fst(655,44-655,81); use=Pulse.Lib.Swap.Spec.fst(655,44-655,81)
                                                    (= (Prims.op_LessThan @x10 @x6) @x19)
                                                    ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(655,78-655,81)
                                                    (< (BoxInt_proj_0 @x15) (BoxInt_proj_0 @x2)))
                                                   ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(655,78-655,81)
                                                   (or
                                                    label_14
                                                    ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(655,78-655,81)
                                                    (<
                                                     (BoxInt_proj_0 @x15)
                                                     (BoxInt_proj_0
                                                      (FStar.Seq.Base.length U_zero @x0 @x1)))))
                                                  :qid @query.28)))))
                                             :qid @query.24)))
                                          :qid @query.23)))
                                       :qid @query.22))))
                                   :qid @query.21)))
                                :qid @query.20))))
                            :qid @query.19)))
                         :qid @query.18))))
                     :qid @query.17))))
                 :qid @query.15)))
              :qid @query.14))))
          :qid @query.13)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.array_swap_outer_invariant, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_BarBar @x0 @x1) (BoxBool (or (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid primitive_Prims.op_BarBar))
  :named primitive_Prims.op_BarBar))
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
;;; Fact-ids: Name Prims.op_BarBar; Namespace Prims
(assert
 (! ;; def=Prims.fst(496,4-496,13); use=Prims.fst(496,4-496,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.bool) (HasType @x1 Prims.bool))
     (HasType (Prims.op_BarBar @x0 @x1) Prims.bool))
    :pattern ((Prims.op_BarBar @x0 @x1))
    :qid typing_Prims.op_BarBar))
  :named typing_Prims.op_BarBar))
(push) ;; push{1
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
; x: nat_up_to n -> Prims.GTot (nat_up_to n)
(declare-fun Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee (Term) Term)
; kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x0) (Tm_type U_zero)))
    :qid kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named kinding_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2)))
    :qid Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_pre_typing_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
; interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1))
     ;; def=Pulse.Lib.Swap.Spec.fst(194,6-195,20); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (Pulse.Lib.Swap.Spec.nat_up_to @x1))
        (HasType (ApplyTT @x0 @x2) (Pulse.Lib.Swap.Spec.nat_up_to @x1)))
       :pattern ((ApplyTT @x0 @x2))
       :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee))







; Encoding query formula : forall (t: Type0)
;   (s0: FStar.Seq.Base.seq t)
;   (n: Prims.nat)
;   (l: Prims.nat)
;   (bz: Pulse.Lib.Swap.Spec.bezout n l)
;   (s: FStar.Seq.Base.seq t)
;   (i: Prims.nat)
;   (j: Prims.nat)
;   (idx: Prims.nat).
;   (* - Could not prove post-condition *)
;   (0 < l /\ l < n /\ n == FStar.Seq.Base.length s0 /\ i < bz.d /\ j < bz.q_n ==>
;     (n >= 0 ==> n > 0) /\
;     (forall (any_result: Prims.nat).
;         n == any_result ==>
;         (forall (any_result:
;             (x: Pulse.Lib.Swap.Spec.nat_up_to n -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;             Pulse.Lib.Swap.Spec.jump n l == any_result ==> i < n))) /\
;   (0 < l /\ l < n /\ n == FStar.Seq.Base.length s0 /\ i < bz.d /\ j < bz.q_n /\
;     idx == Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l) j i /\
;     n == FStar.Seq.Base.length s ==>
;     (forall (any_result: Prims.pos).
;         bz.d == any_result ==>
;         (bz.d > 0 ==> bz.d >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == bz.d ==>
;             bz.d == return_val ==>
;             (forall (any_result: Type0).
;                 Pulse.Lib.Swap.Spec.nat_up_to bz.d == any_result ==>
;                 (forall (any_result: Prims.pos). bz.d == any_result ==> bz.d > 0 ==> bz.d >= 0) /\
;                 (forall (i': Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                     (* - Could not prove post-condition *)
;                     forall (j': Pulse.Lib.Swap.Spec.nat_up_to bz.q_n).
;                       (n >= 0 ==> n > 0) /\
;                       (forall (any_result: Prims.nat).
;                           n == any_result ==>
;                           (forall (any_result:
;                               (x: Pulse.Lib.Swap.Spec.nat_up_to n
;                                   -> Prims.GTot (Pulse.Lib.Swap.Spec.nat_up_to n))).
;                               Pulse.Lib.Swap.Spec.jump n l == any_result ==>
;                               (i' < bz.d ==> i' < n) /\
;                               (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to bz.d).
;                                   i' == any_result ==>
;                                   (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                       Pulse.Lib.Swap.Spec.iter_fun (Pulse.Lib.Swap.Spec.jump n l)
;                                         j'
;                                         i' ==
;                                       any_result ==>
;                                       (any_result < n ==> any_result < FStar.Seq.Base.length s) /\
;                                       (forall (any_result: Pulse.Lib.Swap.Spec.nat_up_to n).
;                                           any_result == any_result ==>
;                                           (forall (any_result: t).
;                                               FStar.Seq.Base.index s any_result == any_result ==>
;                                               (~(i' < i) ==> Prims.hasEq Prims.nat) /\
;                                               (forall (any_result: Prims.bool).
;                                                   (i' < i || i' = i && j' < j) == any_result ==>
;                                                   (forall (k:
;                                                       Prims.pure_post (i:
;                                                           Prims.nat{i < FStar.Seq.Base.length s0})).
;                                                       (forall (x:
;                                                           i: Prims.nat{i < FStar.Seq.Base.length s0})
;                                                         .
;                                                           {:pattern Prims.guard_free (k x)}
;                                                           k x) ==>
;                                                       ((i' < i || i' = i && j' < j) == true ==>
;                                                         (n >= 0 ==> n > 0) /\
;                                                         (forall (any_result: Prims.nat).
;                                                             n == any_result ==>
;                                                             (forall (any_result:
;                                                                 Pulse.Lib.Swap.Spec.nat_up_to n).
;                                                                 Pulse.Lib.Swap.Spec.jump n
;                                                                   l
;                                                                   any_result ==
;                                                                 any_result ==>
;                                                                 Pulse.Lib.Swap.Spec.jump n
;                                                                   l
;                                                                   any_result <
;                                                                 n ==>
;                                                                 Pulse.Lib.Swap.Spec.jump n
;                                                                   l
;                                                                   any_result <
;                                                                 FStar.Seq.Base.length s0))) /\
;                                                       (~((i' < i || i' = i && j' < j) = true) ==>
;                                                         (forall (b: Prims.bool).
;                                                             (i' < i || i' = i && j' < j) == b ==>
;                                                             any_result < n ==>
;                                                             any_result < FStar.Seq.Base.length s0)))
;                                               ))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let array_swap_inner_invariant’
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
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x2 Prims.nat)
       (HasType @x3 Prims.nat)
       (HasType @x4 (Pulse.Lib.Swap.Spec.bezout @x2 @x3))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 Prims.nat)
       (HasType @x7 Prims.nat)
       (HasType @x8 Prims.nat))
      ;; def=Prims.fst(419,66-427,89); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
      (and
       (implies
        ;; def=Pulse.Lib.Swap.Spec.fst(662,2-666,12); use=Pulse.Lib.Swap.Spec.fst(662,2-666,12)
        (and
         ;; def=Pulse.Lib.Swap.Spec.fst(662,2-662,7); use=Pulse.Lib.Swap.Spec.fst(662,2-662,7)
         (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
         ;; def=Pulse.Lib.Swap.Spec.fst(663,2-663,7); use=Pulse.Lib.Swap.Spec.fst(663,2-663,7)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
         ;; def=Pulse.Lib.Swap.Spec.fst(664,2-664,20); use=Pulse.Lib.Swap.Spec.fst(664,2-664,20)
         (= @x2 (FStar.Seq.Base.length U_zero @x0 @x1))
         ;; def=Pulse.Lib.Swap.Spec.fst(665,2-665,10); use=Pulse.Lib.Swap.Spec.fst(665,2-665,10)
         (<
          (BoxInt_proj_0 @x6)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
         ;; def=Pulse.Lib.Swap.Spec.fst(666,2-666,12); use=Pulse.Lib.Swap.Spec.fst(666,2-666,12)
         (<
          (BoxInt_proj_0 @x7)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4))))
        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
        (and
         (implies
          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(667,42-667,43)
          (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(667,42-667,43)
          (or
           label_1
           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(667,42-667,43)
           (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
         (forall ((@x9 Term))
          (! (implies
            (and
             (HasType @x9 Prims.nat)
             ;; def=Pulse.Lib.Swap.Spec.fst(192,3-659,32); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
             (= @x2 @x9))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
            (forall ((@x10 Term))
             (! (implies
               (and
                (HasType @x10 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
                ;; def=Pulse.Lib.Swap.Spec.fst(180,3-667,49); use=Pulse.Lib.Swap.Spec.fst(662,2-667,57)
                (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3) @x10))
               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(667,55-667,56)
               (or
                label_2
                ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(667,55-667,56)
                (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 @x2))))
              :qid @query.2)))
           :qid @query.1))))
       (implies
        ;; def=Pulse.Lib.Swap.Spec.fst(662,2-668,19); use=Pulse.Lib.Swap.Spec.fst(662,2-668,19)
        (and
         ;; def=Pulse.Lib.Swap.Spec.fst(662,2-662,7); use=Pulse.Lib.Swap.Spec.fst(662,2-662,7)
         (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
         ;; def=Pulse.Lib.Swap.Spec.fst(663,2-663,7); use=Pulse.Lib.Swap.Spec.fst(663,2-663,7)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
         ;; def=Pulse.Lib.Swap.Spec.fst(664,2-664,20); use=Pulse.Lib.Swap.Spec.fst(664,2-664,20)
         (= @x2 (FStar.Seq.Base.length U_zero @x0 @x1))
         ;; def=Pulse.Lib.Swap.Spec.fst(665,2-665,10); use=Pulse.Lib.Swap.Spec.fst(665,2-665,10)
         (<
          (BoxInt_proj_0 @x6)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
         ;; def=Pulse.Lib.Swap.Spec.fst(666,2-666,12); use=Pulse.Lib.Swap.Spec.fst(666,2-666,12)
         (<
          (BoxInt_proj_0 @x7)
          (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4)))
         ;; def=Pulse.Lib.Swap.Spec.fst(667,2-667,57); use=Pulse.Lib.Swap.Spec.fst(667,2-667,57)
         (=
          @x8
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x2)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
           @x7
           @x6))
         ;; def=Pulse.Lib.Swap.Spec.fst(668,2-668,19); use=Pulse.Lib.Swap.Spec.fst(668,2-668,19)
         (= @x2 (FStar.Seq.Base.length U_zero @x0 @x5)))
        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
        (forall ((@x9 Term))
         (! (implies
           (and
            (HasType @x9 Prims.pos)
            ;; def=Pulse.Lib.Swap.Spec.fst(189,18-669,29); use=Pulse.Lib.Swap.Spec.fst(669,15-669,29)
            (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x9))
           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
           (and
            (implies
             ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(669,25-669,29)
             (>
              (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
              (BoxInt_proj_0 (BoxInt 0)))
             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(669,25-669,29)
             (or
              label_3
              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(669,25-669,29)
              (>=
               (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
               (BoxInt_proj_0 (BoxInt 0)))))
            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
            (forall ((@x10 Term))
             (! (implies
               (and
                (HasType @x10 Prims.nat)
                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
                (= @x10 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                ;; def=Pulse.Lib.Swap.Spec.fst(189,15-669,29); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
                (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x10))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
               (forall ((@x11 Term))
                (! (implies
                  (and
                   (HasType @x11 (Tm_type U_zero))
                   ;; def=Prims.fst(264,22-264,23); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
                   (=
                    (Pulse.Lib.Swap.Spec.nat_up_to
                     (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                    @x11))
                  ;; def=Pulse.Lib.Swap.Spec.fst(662,2-672,3); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
                  (and
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                   (forall ((@x12 Term))
                    (! (implies
                      (and
                       (HasType @x12 Prims.pos)
                       ;; def=Pulse.Lib.Swap.Spec.fst(189,18-669,29); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                       (= (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4) @x12)
                       ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                       (>
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                        (BoxInt_proj_0 (BoxInt 0))))
                      ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(669,25-669,29)
                      (or
                       label_4
                       ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                       (>=
                        (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
                        (BoxInt_proj_0 (BoxInt 0)))))
                     :qid @query.6))
                   ;; def=Pulse.Lib.Swap.Spec.fst(662,2-672,3); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
                   (forall ((@x12 Term))
                    (! (implies
                      (HasType
                       @x12
                       (Pulse.Lib.Swap.Spec.nat_up_to
                        (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                      ;; def=Pulse.Lib.Swap.Spec.fst(669,31-671,104); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                      (forall ((@x13 Term))
                       (! (implies
                         (HasType
                          @x13
                          (Pulse.Lib.Swap.Spec.nat_up_to
                           (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4)))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                         (and
                          (implies
                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(670,51-670,52)
                           (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
                           ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(670,51-670,52)
                           (or
                            label_5
                            ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(670,51-670,52)
                            (> (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType @x14 Prims.nat)
                              ;; def=Pulse.Lib.Swap.Spec.fst(192,3-659,32); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                              (= @x2 @x14))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                             (forall ((@x15 Term))
                              (! (implies
                                (and
                                 (HasType @x15 (Tm_ghost_arrow_a3f91e5d3ca9f69adcb2bfe4ce96afee @x2))
                                 ;; def=Pulse.Lib.Swap.Spec.fst(180,3-670,58); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                 (= (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3) @x15))
                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                (and
                                 (implies
                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(670,62-670,64)
                                  (<
                                   (BoxInt_proj_0 @x12)
                                   (BoxInt_proj_0
                                    (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                                  ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(670,62-670,64)
                                  (or
                                   label_6
                                   ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(670,62-670,64)
                                   (< (BoxInt_proj_0 @x12) (BoxInt_proj_0 @x2))))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                 (forall ((@x16 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x16
                                      (Pulse.Lib.Swap.Spec.nat_up_to
                                       (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
                                     ;; def=Pulse.Lib.Swap.Spec.fst(182,3-669,13); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                     (= @x12 @x16))
                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                    (forall ((@x17 Term))
                                     (! (implies
                                       (and
                                        (HasType @x17 (Pulse.Lib.Swap.Spec.nat_up_to @x2))
                                        ;; def=Pulse.Lib.Swap.Spec.fst(670,12-670,64); use=Pulse.Lib.Swap.Spec.fst(670,12-670,64)
                                        (=
                                         (Pulse.Lib.Swap.Spec.iter_fun
                                          U_zero
                                          (Pulse.Lib.Swap.Spec.nat_up_to @x2)
                                          (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
                                          @x13
                                          @x12)
                                         @x17))
                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                       (and
                                        (implies
                                         ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(671,20-671,23)
                                         (< (BoxInt_proj_0 @x17) (BoxInt_proj_0 @x2))
                                         ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(671,20-671,23)
                                         (or
                                          label_7
                                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(671,20-671,23)
                                          (<
                                           (BoxInt_proj_0 @x17)
                                           (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5)))))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                        (forall ((@x18 Term))
                                         (! (implies
                                           (and
                                            (HasType @x18 (Pulse.Lib.Swap.Spec.nat_up_to @x2))
                                            ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                            (= @x17 @x18))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                           (forall ((@x19 Term))
                                            (! (implies
                                              (and
                                               (HasType @x19 @x0)
                                               ;; def=Prims.fst(160,41-160,42); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                               (= (FStar.Seq.Base.index U_zero @x0 @x5 @x17) @x19))
                                              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                              (and
                                               (implies
                                                ;; def=Pulse.Lib.Swap.Spec.fst(671,44-671,50); use=Pulse.Lib.Swap.Spec.fst(671,44-671,50)
                                                (not
                                                 ;; def=Pulse.Lib.Swap.Spec.fst(671,44-671,50); use=Pulse.Lib.Swap.Spec.fst(671,44-671,50)
                                                 (< (BoxInt_proj_0 @x12) (BoxInt_proj_0 @x6)))
                                                ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.Swap.Spec.fst(671,55-671,57)
                                                (or
                                                 label_8
                                                 ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.Swap.Spec.fst(671,55-671,57)
                                                 (Valid
                                                  ;; def=Prims.fst(90,23-90,30); use=Pulse.Lib.Swap.Spec.fst(671,55-671,57)
                                                  (Prims.hasEq U_zero Prims.nat))))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                               (forall ((@x20 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x20 Prims.bool)
                                                   ;; def=Pulse.Lib.Swap.Spec.fst(671,44-671,71); use=Pulse.Lib.Swap.Spec.fst(671,44-671,71)
                                                   (=
                                                    (Prims.op_BarBar
                                                     (Prims.op_LessThan @x12 @x6)
                                                     (Prims.op_AmpAmp
                                                      (Prims.op_Equality Prims.nat @x12 @x6)
                                                      (Prims.op_LessThan @x13 @x7)))
                                                    @x20))
                                                  ;; def=Pulse.Lib.Swap.Spec.fst(669,31-671,104); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                  (forall ((@x21 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x21
                                                       (Prims.pure_post
                                                        U_zero
                                                        (Tm_refine_bfee24de0a02daebc80201253b983289
                                                         @x0
                                                         @x1)))
                                                      ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                      (forall ((@x22 Term))
                                                       (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                        (Valid
                                                         ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                         (ApplyTT @x21 @x22))
                                                        :pattern ((ApplyTT @x21 @x22))
                                                        :qid @query.17)))
                                                     ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                     (and
                                                      (implies
                                                       ;; def=Pulse.Lib.Swap.Spec.fst(671,44-671,72); use=Pulse.Lib.Swap.Spec.fst(671,44-671,72)
                                                       (=
                                                        (Prims.op_BarBar
                                                         (Prims.op_LessThan @x12 @x6)
                                                         (Prims.op_AmpAmp
                                                          (Prims.op_Equality Prims.nat @x12 @x6)
                                                          (Prims.op_LessThan @x13 @x7)))
                                                        (BoxBool true))
                                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                       (and
                                                        (implies
                                                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(671,84-671,85)
                                                         (>=
                                                          (BoxInt_proj_0 @x2)
                                                          (BoxInt_proj_0 (BoxInt 0)))
                                                         ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(671,84-671,85)
                                                         (or
                                                          label_9
                                                          ;; def=Prims.fst(645,18-645,23); use=Pulse.Lib.Swap.Spec.fst(671,84-671,85)
                                                          (>
                                                           (BoxInt_proj_0 @x2)
                                                           (BoxInt_proj_0 (BoxInt 0)))))
                                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                        (forall ((@x22 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType @x22 Prims.nat)
                                                            ;; def=Pulse.Lib.Swap.Spec.fst(192,3-659,32); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                            (= @x2 @x22))
                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                           (forall ((@x23 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x23
                                                                (Pulse.Lib.Swap.Spec.nat_up_to @x2))
                                                               ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=Pulse.Lib.Swap.Spec.fst(671,31-671,94)
                                                               (=
                                                                (Pulse.Lib.Swap.Spec.jump
                                                                 @x2
                                                                 @x3
                                                                 @x17)
                                                                @x23)
                                                               ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(671,78-671,94)
                                                               (<
                                                                (BoxInt_proj_0
                                                                 (Pulse.Lib.Swap.Spec.jump
                                                                  @x2
                                                                  @x3
                                                                  @x17))
                                                                (BoxInt_proj_0 @x2)))
                                                              ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(671,78-671,94)
                                                              (or
                                                               label_10
                                                               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(671,78-671,94)
                                                               (<
                                                                (BoxInt_proj_0
                                                                 (Pulse.Lib.Swap.Spec.jump
                                                                  @x2
                                                                  @x3
                                                                  @x17))
                                                                (BoxInt_proj_0
                                                                 (FStar.Seq.Base.length
                                                                  U_zero
                                                                  @x0
                                                                  @x1)))))
                                                             :qid @query.19)))
                                                          :qid @query.18))))
                                                      (implies
                                                       ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                       (not
                                                        ;; def=Pulse.Lib.Swap.Spec.fst(671,44-671,72); use=Pulse.Lib.Swap.Spec.fst(671,44-671,72)
                                                        (=
                                                         (Prims.op_BarBar
                                                          (Prims.op_LessThan @x12 @x6)
                                                          (Prims.op_AmpAmp
                                                           (Prims.op_Equality Prims.nat @x12 @x6)
                                                           (Prims.op_LessThan @x13 @x7)))
                                                         (BoxBool true)))
                                                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
                                                       (forall ((@x22 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x22 Prims.bool)
                                                           ;; def=Pulse.Lib.Swap.Spec.fst(671,44-671,103); use=Pulse.Lib.Swap.Spec.fst(671,44-671,103)
                                                           (=
                                                            (Prims.op_BarBar
                                                             (Prims.op_LessThan @x12 @x6)
                                                             (Prims.op_AmpAmp
                                                              (Prims.op_Equality Prims.nat @x12 @x6)
                                                              (Prims.op_LessThan @x13 @x7)))
                                                            @x22)
                                                           ;; def=Pulse.Lib.Swap.Spec.fst(189,46-189,51); use=Pulse.Lib.Swap.Spec.fst(671,100-671,103)
                                                           (<
                                                            (BoxInt_proj_0 @x17)
                                                            (BoxInt_proj_0 @x2)))
                                                          ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(671,100-671,103)
                                                          (or
                                                           label_11
                                                           ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(671,100-671,103)
                                                           (<
                                                            (BoxInt_proj_0 @x17)
                                                            (BoxInt_proj_0
                                                             (FStar.Seq.Base.length U_zero @x0 @x1)))))
                                                         :qid @query.20)))))
                                                    :qid @query.16)))
                                                 :qid @query.15))))
                                             :qid @query.14)))
                                          :qid @query.13))))
                                      :qid @query.12)))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9))))
                        :qid @query.8)))
                     :qid @query.7))))
                 :qid @query.5)))
              :qid @query.4))))
          :qid @query.3)))))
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

; QUERY ID: (Pulse.Lib.Swap.Spec.array_swap_inner_invariant, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Seq.Base.upd (Universe Term Term Term Term) Term)
(declare-fun
 Pulse.Lib.Swap.Spec.array_swap_inner_invariant
 (Term Term Term Term Term Term Term Term Term)
 Term)
(declare-fun
 Pulse.Lib.Swap.Spec.array_swap_outer_invariant
 (Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_094154e2310c7c335bf0627bc31b30ac (Term Term Term Term Term Term Term Term) Term)
(declare-fun Tm_abs_39ef414a3574c6361991686d3422d0e8 (Term Term Term Term Term) Term)
(declare-fun
 Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241
 (Term Term Term Term Term Term Term Term Term)
 Term)
(declare-fun Tm_abs_99059bc3ebcf41d4e941334163798677 (Term Term Term Term Term Term Term) Term)
(declare-fun Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c (Term Term Term Term Term Term Term Term) Term)
; i': nat_up_to bz.d -> Prims.GTot prop
(declare-fun Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 (Term) Term)
; j: nat_up_to bz.q_n -> Prims.GTot prop
(declare-fun Tm_arrow_eee5d242a46344558280f128d10abb05 (Term) Term)
(declare-fun Tm_refine_0817137556c8403efcddf9d82e1767c5 (Universe Term Term) Term)
(declare-fun Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd (Universe Term Term Term) Term)
; interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(649,15-649,29); use=Pulse.Lib.Swap.Spec.fst(649,10-649,30)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(649,15-649,29); use=Pulse.Lib.Swap.Spec.fst(649,10-649,30)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x1)))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
; interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(653,16-653,32); use=Pulse.Lib.Swap.Spec.fst(653,12-653,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x1))
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(653,16-653,32); use=Pulse.Lib.Swap.Spec.fst(653,12-653,33)
      (forall ((@x2 Term))
       (! (implies
         (HasType
          @x2
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x1)))
         (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_eee5d242a46344558280f128d10abb05 @x1)))
    :qid Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named Pulse.Lib.Swap.Spec_interpretation_Tm_arrow_eee5d242a46344558280f128d10abb05))
; Equation for Pulse.Lib.Swap.Spec.array_swap_inner_invariant
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(658,4-658,30); use=Pulse.Lib.Swap.Spec.fst(658,4-658,30)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.l_and
         (Prims.l_and
          (Prims.l_and
           (Prims.l_and
            (Prims.b2t (Prims.op_LessThan (BoxInt 0) @x3))
            (Prims.b2t (Prims.op_LessThan @x3 @x2)))
           (Prims.eq2 U_zero Prims.nat @x2 (FStar.Seq.Base.length U_zero @x0 @x1)))
          (Prims.b2t (Prims.op_LessThan @x6 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))))
         (Prims.b2t (Prims.op_LessThan @x7 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4))))
        (Prims.eq2
         U_zero
         Prims.nat
         @x8
         (Pulse.Lib.Swap.Spec.iter_fun
          U_zero
          (Pulse.Lib.Swap.Spec.nat_up_to @x2)
          (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
          @x7
          @x6)))
       (Prims.eq2 U_zero Prims.nat @x2 (FStar.Seq.Base.length U_zero @x0 @x5)))
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
       (Tm_abs_094154e2310c7c335bf0627bc31b30ac @x4 @x0 @x5 @x2 @x3 @x1 @x6 @x7))))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid defn_equation_Pulse.Lib.Swap.Spec.array_swap_inner_invariant))
  :named defn_equation_Pulse.Lib.Swap.Spec.array_swap_inner_invariant))
; Equation for Pulse.Lib.Swap.Spec.array_swap_outer_invariant
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(640,4-640,30); use=Pulse.Lib.Swap.Spec.fst(640,4-640,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Pulse.Lib.Swap.Spec.array_swap_outer_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.l_and
         (Prims.l_and
          (Prims.l_and
           (Prims.b2t (Prims.op_LessThan (BoxInt 0) @x3))
           (Prims.b2t (Prims.op_LessThan @x3 @x2)))
          (Prims.b2t
           (Prims.op_LessThanOrEqual @x6 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))))
         (Prims.eq2 U_zero Prims.nat @x2 (FStar.Seq.Base.length U_zero @x0 @x1)))
        (Prims.eq2 U_zero Prims.nat @x2 (FStar.Seq.Base.length U_zero @x0 @x5)))
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
        (Tm_abs_39ef414a3574c6361991686d3422d0e8 @x4 @x0 @x5 @x2 @x3)))
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4))
       (Tm_abs_99059bc3ebcf41d4e941334163798677 @x4 @x0 @x5 @x2 @x3 @x1 @x6))))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_outer_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid defn_equation_Pulse.Lib.Swap.Spec.array_swap_outer_invariant))
  :named defn_equation_Pulse.Lib.Swap.Spec.array_swap_outer_invariant))
; Equation for Pulse.Lib.Swap.Spec.array_swap_inner_invariant
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(658,4-658,30); use=Pulse.Lib.Swap.Spec.fst(658,4-658,30)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (Valid (Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     ;; def=Pulse.Lib.Swap.Spec.fst(662,2-672,3); use=Pulse.Lib.Swap.Spec.fst(662,2-672,3)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(662,2-662,7); use=Pulse.Lib.Swap.Spec.fst(662,2-662,7)
      (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
      ;; def=Pulse.Lib.Swap.Spec.fst(663,2-663,7); use=Pulse.Lib.Swap.Spec.fst(663,2-663,7)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
      ;; def=Pulse.Lib.Swap.Spec.fst(664,2-664,20); use=Pulse.Lib.Swap.Spec.fst(664,2-664,20)
      (= @x2 (FStar.Seq.Base.length U_zero @x0 @x1))
      ;; def=Pulse.Lib.Swap.Spec.fst(665,2-665,10); use=Pulse.Lib.Swap.Spec.fst(665,2-665,10)
      (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
      ;; def=Pulse.Lib.Swap.Spec.fst(666,2-666,12); use=Pulse.Lib.Swap.Spec.fst(666,2-666,12)
      (< (BoxInt_proj_0 @x7) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4)))
      ;; def=Pulse.Lib.Swap.Spec.fst(667,2-667,57); use=Pulse.Lib.Swap.Spec.fst(667,2-667,57)
      (=
       @x8
       (Pulse.Lib.Swap.Spec.iter_fun
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x2)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
        @x7
        @x6))
      ;; def=Pulse.Lib.Swap.Spec.fst(668,2-668,19); use=Pulse.Lib.Swap.Spec.fst(668,2-668,19)
      (= @x2 (FStar.Seq.Base.length U_zero @x0 @x5))
      ;; def=Pulse.Lib.Swap.Spec.fst(669,2-672,3); use=Pulse.Lib.Swap.Spec.fst(669,2-672,3)
      (forall ((@x9 Term) (@x10 Term))
       (! (implies
         (and
          (HasType
           @x9
           (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
          (HasType
           @x10
           (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4))))
         ;; def=Pulse.Lib.Swap.Spec.fst(671,8-671,104); use=Pulse.Lib.Swap.Spec.fst(671,8-671,104)
         (=
          (FStar.Seq.Base.index
           U_zero
           @x0
           @x5
           (Pulse.Lib.Swap.Spec.iter_fun
            U_zero
            (Pulse.Lib.Swap.Spec.nat_up_to @x2)
            (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
            @x10
            @x9))
          (FStar.Seq.Base.index
           U_zero
           @x0
           @x1
           (let
             ((@lb11
               (Prims.op_BarBar
                (Prims.op_LessThan @x9 @x6)
                (Prims.op_AmpAmp (Prims.op_Equality Prims.nat @x9 @x6) (Prims.op_LessThan @x10 @x7)))))
            (ite
             (= @lb11 (BoxBool true))
             (Pulse.Lib.Swap.Spec.jump
              @x2
              @x3
              (Pulse.Lib.Swap.Spec.iter_fun
               U_zero
               (Pulse.Lib.Swap.Spec.nat_up_to @x2)
               (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
               @x10
               @x9))
             (Pulse.Lib.Swap.Spec.iter_fun
              U_zero
              (Pulse.Lib.Swap.Spec.nat_up_to @x2)
              (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
              @x10
              @x9))))))
        :qid equation_Pulse.Lib.Swap.Spec.array_swap_inner_invariant.1))))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid equation_Pulse.Lib.Swap.Spec.array_swap_inner_invariant))
  :named equation_Pulse.Lib.Swap.Spec.array_swap_inner_invariant))
; Equation for Pulse.Lib.Swap.Spec.array_swap_outer_invariant
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(640,4-640,30); use=Pulse.Lib.Swap.Spec.fst(640,4-640,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (Valid (Pulse.Lib.Swap.Spec.array_swap_outer_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6))
     ;; def=Pulse.Lib.Swap.Spec.fst(644,2-656,3); use=Pulse.Lib.Swap.Spec.fst(644,2-656,3)
     (and
      ;; def=Pulse.Lib.Swap.Spec.fst(644,2-644,7); use=Pulse.Lib.Swap.Spec.fst(644,2-644,7)
      (< (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x3))
      ;; def=Pulse.Lib.Swap.Spec.fst(645,2-645,7); use=Pulse.Lib.Swap.Spec.fst(645,2-645,7)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x2))
      ;; def=Pulse.Lib.Swap.Spec.fst(646,2-646,11); use=Pulse.Lib.Swap.Spec.fst(646,2-646,11)
      (<= (BoxInt_proj_0 @x6) (BoxInt_proj_0 (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
      ;; def=Pulse.Lib.Swap.Spec.fst(647,2-647,20); use=Pulse.Lib.Swap.Spec.fst(647,2-647,20)
      (= @x2 (FStar.Seq.Base.length U_zero @x0 @x1))
      ;; def=Pulse.Lib.Swap.Spec.fst(648,2-648,19); use=Pulse.Lib.Swap.Spec.fst(648,2-648,19)
      (= @x2 (FStar.Seq.Base.length U_zero @x0 @x5))
      ;; def=Pulse.Lib.Swap.Spec.fst(649,2-651,3); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
      (forall ((@x7 Term))
       (! (implies
         (HasType
          @x7
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
         ;; def=Pulse.Lib.Swap.Spec.fst(650,4-650,81); use=Pulse.Lib.Swap.Spec.fst(650,4-650,81)
         (=
          (FStar.Seq.Base.index U_zero @x0 @x5 @x7)
          (FStar.Seq.Base.index
           U_zero
           @x0
           @x5
           (Pulse.Lib.Swap.Spec.iter_fun
            U_zero
            (Pulse.Lib.Swap.Spec.nat_up_to @x2)
            (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
            (BoxInt 0)
            @x7))))
        :qid equation_Pulse.Lib.Swap.Spec.array_swap_outer_invariant.1))
      ;; def=Pulse.Lib.Swap.Spec.fst(652,2-656,3); use=Pulse.Lib.Swap.Spec.fst(652,2-656,3)
      (forall ((@x7 Term))
       (! (implies
         (HasType
          @x7
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x4)))
         ;; def=Pulse.Lib.Swap.Spec.fst(653,4-655,83); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
         (forall ((@x8 Term))
          (! (implies
            (HasType
             @x8
             (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x4)))
            ;; def=Pulse.Lib.Swap.Spec.fst(655,8-655,82); use=Pulse.Lib.Swap.Spec.fst(655,8-655,82)
            (=
             (FStar.Seq.Base.index
              U_zero
              @x0
              @x5
              (Pulse.Lib.Swap.Spec.iter_fun
               U_zero
               (Pulse.Lib.Swap.Spec.nat_up_to @x2)
               (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
               @x8
               @x7))
             (FStar.Seq.Base.index
              U_zero
              @x0
              @x1
              (let ((@lb9 (Prims.op_LessThan @x7 @x6)))
               (ite
                (= @lb9 (BoxBool true))
                (Pulse.Lib.Swap.Spec.jump
                 @x2
                 @x3
                 (Pulse.Lib.Swap.Spec.iter_fun
                  U_zero
                  (Pulse.Lib.Swap.Spec.nat_up_to @x2)
                  (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
                  @x8
                  @x7))
                (Pulse.Lib.Swap.Spec.iter_fun
                 U_zero
                 (Pulse.Lib.Swap.Spec.nat_up_to @x2)
                 (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x2) @x3)
                 @x8
                 @x7))))))
           :qid equation_Pulse.Lib.Swap.Spec.array_swap_outer_invariant.3)))
        :qid equation_Pulse.Lib.Swap.Spec.array_swap_outer_invariant.2))))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_outer_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid equation_Pulse.Lib.Swap.Spec.array_swap_outer_invariant))
  :named equation_Pulse.Lib.Swap.Spec.array_swap_outer_invariant))
; haseq for Tm_refine_0817137556c8403efcddf9d82e1767c5
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
  :named haseqTm_refine_0817137556c8403efcddf9d82e1767c5))
; haseq for Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named haseqTm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; interpretation_Tm_abs_094154e2310c7c335bf0627bc31b30ac
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(669,31-671,104); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_094154e2310c7c335bf0627bc31b30ac @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0)
     (Prims.l_Forall
      U_zero
      (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x1))
      (Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241 @x1 @x2 @x3 @x4 @x5 @x0 @x6 @x7 @x8)))
    :pattern
     ((ApplyTT (Tm_abs_094154e2310c7c335bf0627bc31b30ac @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_094154e2310c7c335bf0627bc31b30ac))
  :named interpretation_Tm_abs_094154e2310c7c335bf0627bc31b30ac))
; interpretation_Tm_abs_39ef414a3574c6361991686d3422d0e8
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(649,2-651,3); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_39ef414a3574c6361991686d3422d0e8 @x1 @x2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      U_zero
      @x2
      (FStar.Seq.Base.index U_zero @x2 @x3 @x0)
      (FStar.Seq.Base.index
       U_zero
       @x2
       @x3
       (Pulse.Lib.Swap.Spec.iter_fun
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x4)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
        (BoxInt 0)
        @x0))))
    :pattern ((ApplyTT (Tm_abs_39ef414a3574c6361991686d3422d0e8 @x1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_39ef414a3574c6361991686d3422d0e8))
  :named interpretation_Tm_abs_39ef414a3574c6361991686d3422d0e8))
; interpretation_Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(669,31-671,104); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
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
   (! (=
     (ApplyTT (Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9) @x0)
     (Prims.eq2
      U_zero
      @x2
      (FStar.Seq.Base.index
       U_zero
       @x2
       @x3
       (Pulse.Lib.Swap.Spec.iter_fun
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x4)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
        @x0
        @x6))
      (FStar.Seq.Base.index
       U_zero
       @x2
       @x7
       (let
         ((@lb10
           (Prims.op_BarBar
            (Prims.op_LessThan @x6 @x8)
            (Prims.op_AmpAmp (Prims.op_Equality Prims.nat @x6 @x8) (Prims.op_LessThan @x0 @x9)))))
        (ite
         (= @lb10 (BoxBool true))
         (Pulse.Lib.Swap.Spec.jump
          @x4
          @x5
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x4)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
           @x0
           @x6))
         (Pulse.Lib.Swap.Spec.iter_fun
          U_zero
          (Pulse.Lib.Swap.Spec.nat_up_to @x4)
          (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
          @x0
          @x6))))))
    :pattern
     ((ApplyTT (Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9) @x0))
    :qid interpretation_Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241))
  :named interpretation_Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241))
; interpretation_Tm_abs_99059bc3ebcf41d4e941334163798677
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(652,2-656,3); use=Pulse.Lib.Swap.Spec.fst(652,2-656,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (Tm_abs_99059bc3ebcf41d4e941334163798677 @x1 @x2 @x3 @x4 @x5 @x6 @x7) @x0)
     (Prims.l_Forall
      U_zero
      (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x1))
      (Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c @x1 @x2 @x3 @x4 @x5 @x0 @x6 @x7)))
    :pattern ((ApplyTT (Tm_abs_99059bc3ebcf41d4e941334163798677 @x1 @x2 @x3 @x4 @x5 @x6 @x7) @x0))
    :qid interpretation_Tm_abs_99059bc3ebcf41d4e941334163798677))
  :named interpretation_Tm_abs_99059bc3ebcf41d4e941334163798677))
; interpretation_Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(653,4-655,83); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT (Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0)
     (Prims.eq2
      U_zero
      @x2
      (FStar.Seq.Base.index
       U_zero
       @x2
       @x3
       (Pulse.Lib.Swap.Spec.iter_fun
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to @x4)
        (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
        @x0
        @x6))
      (FStar.Seq.Base.index
       U_zero
       @x2
       @x7
       (let ((@lb9 (Prims.op_LessThan @x6 @x8)))
        (ite
         (= @lb9 (BoxBool true))
         (Pulse.Lib.Swap.Spec.jump
          @x4
          @x5
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x4)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
           @x0
           @x6))
         (Pulse.Lib.Swap.Spec.iter_fun
          U_zero
          (Pulse.Lib.Swap.Spec.nat_up_to @x4)
          (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x4) @x5)
          @x0
          @x6))))))
    :pattern
     ((ApplyTT (Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) @x0))
    :qid interpretation_Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c))
  :named interpretation_Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c))
; kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(649,15-649,29); use=Pulse.Lib.Swap.Spec.fst(649,10-649,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
  :named kinding_Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71))
; kinding_Tm_arrow_eee5d242a46344558280f128d10abb05
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(653,16-653,32); use=Pulse.Lib.Swap.Spec.fst(653,12-653,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_eee5d242a46344558280f128d10abb05))
  :named kinding_Tm_arrow_eee5d242a46344558280f128d10abb05))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(652,2-656,3); use=Pulse.Lib.Swap.Spec.fst(652,2-656,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
       (Tm_abs_99059bc3ebcf41d4e941334163798677 @x0 @x1 @x2 @x3 @x4 @x5 @x6)))
     ;; def=Pulse.Lib.Swap.Spec.fst(652,2-656,3); use=Pulse.Lib.Swap.Spec.fst(652,2-656,3)
     (forall ((@x7 Term))
      (! (implies
        (HasType
         @x7
         (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0)))
        ;; def=Pulse.Lib.Swap.Spec.fst(653,4-655,83); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
        (forall ((@x8 Term))
         (! (implies
           (HasType
            @x8
            (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0)))
           ;; def=Pulse.Lib.Swap.Spec.fst(655,8-655,82); use=Pulse.Lib.Swap.Spec.fst(655,8-655,82)
           (=
            (FStar.Seq.Base.index
             U_zero
             @x1
             @x2
             (Pulse.Lib.Swap.Spec.iter_fun
              U_zero
              (Pulse.Lib.Swap.Spec.nat_up_to @x3)
              (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
              @x8
              @x7))
            (FStar.Seq.Base.index
             U_zero
             @x1
             @x5
             (let ((@lb9 (Prims.op_LessThan @x7 @x6)))
              (ite
               (= @lb9 (BoxBool true))
               (Pulse.Lib.Swap.Spec.jump
                @x3
                @x4
                (Pulse.Lib.Swap.Spec.iter_fun
                 U_zero
                 (Pulse.Lib.Swap.Spec.nat_up_to @x3)
                 (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
                 @x8
                 @x7))
               (Pulse.Lib.Swap.Spec.iter_fun
                U_zero
                (Pulse.Lib.Swap.Spec.nat_up_to @x3)
                (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
                @x8
                @x7))))))
          :qid l_quant_interp_356e4e5443d360e43e387704b640b51c.2)))
       :qid l_quant_interp_356e4e5443d360e43e387704b640b51c.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
        (Tm_abs_99059bc3ebcf41d4e941334163798677 @x0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid l_quant_interp_356e4e5443d360e43e387704b640b51c))
  :named l_quant_interp_356e4e5443d360e43e387704b640b51c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(653,4-655,83); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
       (Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     ;; def=Pulse.Lib.Swap.Spec.fst(653,4-655,83); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
     (forall ((@x8 Term))
      (! (implies
        (HasType
         @x8
         (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0)))
        ;; def=Pulse.Lib.Swap.Spec.fst(655,8-655,82); use=Pulse.Lib.Swap.Spec.fst(655,8-655,82)
        (=
         (FStar.Seq.Base.index
          U_zero
          @x1
          @x2
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x3)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
           @x8
           @x5))
         (FStar.Seq.Base.index
          U_zero
          @x1
          @x6
          (let ((@lb9 (Prims.op_LessThan @x5 @x7)))
           (ite
            (= @lb9 (BoxBool true))
            (Pulse.Lib.Swap.Spec.jump
             @x3
             @x4
             (Pulse.Lib.Swap.Spec.iter_fun
              U_zero
              (Pulse.Lib.Swap.Spec.nat_up_to @x3)
              (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
              @x8
              @x5))
            (Pulse.Lib.Swap.Spec.iter_fun
             U_zero
             (Pulse.Lib.Swap.Spec.nat_up_to @x3)
             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
             @x8
             @x5))))))
       :qid l_quant_interp_45d3c37884b6db6babd30bf93091a09c.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))
        (Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid l_quant_interp_45d3c37884b6db6babd30bf93091a09c))
  :named l_quant_interp_45d3c37884b6db6babd30bf93091a09c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(669,2-672,3); use=Pulse.Lib.Swap.Spec.fst(669,2-672,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
       (Tm_abs_094154e2310c7c335bf0627bc31b30ac @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
     ;; def=Pulse.Lib.Swap.Spec.fst(669,2-672,3); use=Pulse.Lib.Swap.Spec.fst(669,2-672,3)
     (forall ((@x8 Term) (@x9 Term))
      (! (implies
        (and
         (HasType
          @x8
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0)))
         (HasType
          @x9
          (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x0))))
        ;; def=Pulse.Lib.Swap.Spec.fst(671,8-671,104); use=Pulse.Lib.Swap.Spec.fst(671,8-671,104)
        (=
         (FStar.Seq.Base.index
          U_zero
          @x1
          @x2
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x3)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
           @x9
           @x8))
         (FStar.Seq.Base.index
          U_zero
          @x1
          @x5
          (let
            ((@lb10
              (Prims.op_BarBar
               (Prims.op_LessThan @x8 @x6)
               (Prims.op_AmpAmp (Prims.op_Equality Prims.nat @x8 @x6) (Prims.op_LessThan @x9 @x7)))))
           (ite
            (= @lb10 (BoxBool true))
            (Pulse.Lib.Swap.Spec.jump
             @x3
             @x4
             (Pulse.Lib.Swap.Spec.iter_fun
              U_zero
              (Pulse.Lib.Swap.Spec.nat_up_to @x3)
              (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
              @x9
              @x8))
            (Pulse.Lib.Swap.Spec.iter_fun
             U_zero
             (Pulse.Lib.Swap.Spec.nat_up_to @x3)
             (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
             @x9
             @x8))))))
       :qid l_quant_interp_8ff3f559dbd25e71beb8268f4bd3edb7.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
        (Tm_abs_094154e2310c7c335bf0627bc31b30ac @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid l_quant_interp_8ff3f559dbd25e71beb8268f4bd3edb7))
  :named l_quant_interp_8ff3f559dbd25e71beb8268f4bd3edb7))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(649,2-651,3); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
       (Tm_abs_39ef414a3574c6361991686d3422d0e8 @x0 @x1 @x2 @x3 @x4)))
     ;; def=Pulse.Lib.Swap.Spec.fst(649,2-651,3); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
     (forall ((@x5 Term))
      (! (implies
        (HasType
         @x5
         (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0)))
        ;; def=Pulse.Lib.Swap.Spec.fst(650,4-650,81); use=Pulse.Lib.Swap.Spec.fst(650,4-650,81)
        (=
         (FStar.Seq.Base.index U_zero @x1 @x2 @x5)
         (FStar.Seq.Base.index
          U_zero
          @x1
          @x2
          (Pulse.Lib.Swap.Spec.iter_fun
           U_zero
           (Pulse.Lib.Swap.Spec.nat_up_to @x3)
           (ApplyTT (ApplyTT Pulse.Lib.Swap.Spec.jump@tok @x3) @x4)
           (BoxInt 0)
           @x5))))
       :qid l_quant_interp_ce6ecb5a688191e7e6e82b8069136996.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Pulse.Lib.Swap.Spec.nat_up_to (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__d @x0))
        (Tm_abs_39ef414a3574c6361991686d3422d0e8 @x0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_ce6ecb5a688191e7e6e82b8069136996))
  :named l_quant_interp_ce6ecb5a688191e7e6e82b8069136996))
; Lemma: FStar.Seq.Base.lemma_index_upd1
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd1; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     ;; def=FStar.Seq.Base.fsti(140,11-140,37); use=FStar.Seq.Base.fsti(140,11-140,37)
     (= (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3) @x4))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x3))
    :qid lemma_FStar.Seq.Base.lemma_index_upd1))
  :named lemma_FStar.Seq.Base.lemma_index_upd1))
; Lemma: FStar.Seq.Base.lemma_index_upd2
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1)
      (HasType @x5 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Base.fsti(145,11-145,45); use=FStar.Seq.Base.fsti(145,11-145,45)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5)
      (FStar.Seq.Base.index @u0 @x1 @x2 @x5)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) @x5))
    :qid lemma_FStar.Seq.Base.lemma_index_upd2))
  :named lemma_FStar.Seq.Base.lemma_index_upd2))
; Lemma: FStar.Seq.Base.lemma_len_upd
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 Prims.nat)
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x2 @x1)))
     ;; def=FStar.Seq.Base.fsti(119,11-119,42); use=FStar.Seq.Base.fsti(119,11-119,42)
     (=
      (FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3))
      (FStar.Seq.Base.length @u0 @x1 @x4)))
    :pattern ((FStar.Seq.Base.length @u0 @x1 (FStar.Seq.Base.upd @u0 @x1 @x4 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_len_upd))
  :named lemma_FStar.Seq.Base.lemma_len_upd))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x4))
      ;; def=FStar.Seq.Base.fsti(117,54-117,66); use=FStar.Seq.Base.fsti(117,54-117,66)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_interpretation_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Base.fsti(143,80-143,84); use=FStar.Seq.Base.fsti(143,80-143,84)
      (not (= @x1 @x3))
      ;; def=FStar.Seq.Base.fsti(143,88-143,100); use=FStar.Seq.Base.fsti(143,88-143,100)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_interpretation_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_len_upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(117,46-117,67); use=FStar.Seq.Base.fsti(117,46-117,67)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0817137556c8403efcddf9d82e1767c5 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
  :named refinement_kinding_Tm_refine_0817137556c8403efcddf9d82e1767c5))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.lemma_index_upd2; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(143,74-143,101); use=FStar.Seq.Base.fsti(143,74-143,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
  :named refinement_kinding_Tm_refine_6cba8b694d7fbf759331b42d86bb8cbd))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.upd; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(56,4-56,7); use=FStar.Seq.Base.fsti(56,4-56,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Seq.Base.upd))
  :named typing_FStar.Seq.Base.upd))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(658,4-658,30); use=Pulse.Lib.Swap.Spec.fst(658,4-658,30)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Seq.Base.seq U_zero @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 Prims.nat)
      (HasType @x4 (Pulse.Lib.Swap.Spec.bezout @x2 @x3))
      (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
      (HasType @x6 Prims.nat)
      (HasType @x7 Prims.nat)
      (HasType @x8 Prims.nat))
     (HasType
      (Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      Prims.prop))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Pulse.Lib.Swap.Spec.array_swap_inner_invariant))
  :named typing_Pulse.Lib.Swap.Spec.array_swap_inner_invariant))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(640,4-640,30); use=Pulse.Lib.Swap.Spec.fst(640,4-640,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type U_zero))
      (HasType @x1 (FStar.Seq.Base.seq U_zero @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 Prims.nat)
      (HasType @x4 (Pulse.Lib.Swap.Spec.bezout @x2 @x3))
      (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
      (HasType @x6 Prims.nat))
     (HasType
      (Pulse.Lib.Swap.Spec.array_swap_outer_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6)
      Prims.prop))
    :pattern ((Pulse.Lib.Swap.Spec.array_swap_outer_invariant @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Pulse.Lib.Swap.Spec.array_swap_outer_invariant))
  :named typing_Pulse.Lib.Swap.Spec.array_swap_outer_invariant))
; typing_Tm_abs_094154e2310c7c335bf0627bc31b30ac
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(669,31-671,104); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_094154e2310c7c335bf0627bc31b30ac @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0))
    :pattern ((Tm_abs_094154e2310c7c335bf0627bc31b30ac @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_094154e2310c7c335bf0627bc31b30ac))
  :named typing_Tm_abs_094154e2310c7c335bf0627bc31b30ac))
; typing_Tm_abs_39ef414a3574c6361991686d3422d0e8
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(649,2-651,3); use=Pulse.Lib.Swap.Spec.fst(649,2-651,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_39ef414a3574c6361991686d3422d0e8 @x0 @x1 @x2 @x3 @x4)
     (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0))
    :pattern ((Tm_abs_39ef414a3574c6361991686d3422d0e8 @x0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_39ef414a3574c6361991686d3422d0e8))
  :named typing_Tm_abs_39ef414a3574c6361991686d3422d0e8))
; typing_Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_inner_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(669,31-671,104); use=Pulse.Lib.Swap.Spec.fst(669,31-671,104)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241 @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0))
    :pattern ((Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241 @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241))
  :named typing_Tm_abs_5fe6944ef33b4744a6c7d1cb1969f241))
; typing_Tm_abs_99059bc3ebcf41d4e941334163798677
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(652,2-656,3); use=Pulse.Lib.Swap.Spec.fst(652,2-656,3)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_abs_99059bc3ebcf41d4e941334163798677 @x0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_arrow_52a69e15d6af3ee83708e0a2e1d7cf71 @x0))
    :pattern ((Tm_abs_99059bc3ebcf41d4e941334163798677 @x0 @x1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_Tm_abs_99059bc3ebcf41d4e941334163798677))
  :named typing_Tm_abs_99059bc3ebcf41d4e941334163798677))
; typing_Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c
;;; Fact-ids: Name Pulse.Lib.Swap.Spec.array_swap_outer_invariant; Namespace Pulse.Lib.Swap.Spec
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(653,4-655,83); use=Pulse.Lib.Swap.Spec.fst(653,4-655,83)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_arrow_eee5d242a46344558280f128d10abb05 @x0))
    :pattern ((Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c))
  :named typing_Tm_abs_ef0d271bc3ffe754e74907c5bf7f772c))
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun
 Tm_refine_653a9e90c5712031f487c34e0633db7d
 (Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(686,12-689,3); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_653a9e90c5712031f487c34e0633db7d @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_653a9e90c5712031f487c34e0633db7d @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_653a9e90c5712031f487c34e0633db7d))
  :named refinement_kinding_Tm_refine_653a9e90c5712031f487c34e0633db7d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(686,12-689,3); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
  (forall
    ((@u0 Fuel)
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
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_653a9e90c5712031f487c34e0633db7d @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Swap.Spec.fst(687,4-687,50); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
      (Valid
       ;; def=Pulse.Lib.Swap.Spec.fst(687,4-687,50); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
       (Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
      ;; def=Pulse.Lib.Swap.Spec.fst(688,4-688,24); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
      (not
       ;; def=Pulse.Lib.Swap.Spec.fst(688,7-688,23); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
       (<
        (BoxInt_proj_0 @x9)
        (BoxInt_proj_0
         (Prims.op_Subtraction (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x6) (BoxInt 1)))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_653a9e90c5712031f487c34e0633db7d @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_653a9e90c5712031f487c34e0633db7d))
  :named refinement_interpretation_Tm_refine_653a9e90c5712031f487c34e0633db7d))
; haseq for Tm_refine_653a9e90c5712031f487c34e0633db7d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Swap.Spec.fst(686,12-689,3); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_653a9e90c5712031f487c34e0633db7d @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_653a9e90c5712031f487c34e0633db7d @x0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_653a9e90c5712031f487c34e0633db7d))
  :named haseqTm_refine_653a9e90c5712031f487c34e0633db7d))
; Encoding query formula : forall (t: Type0)
;   (n: Prims.nat)
;   (l: Prims.nat)
;   (bz: Pulse.Lib.Swap.Spec.bezout n l)
;   (s0: FStar.Seq.Base.seq t)
;   (s: FStar.Seq.Base.seq t)
;   (i: Prims.nat)
;   (j: Prims.nat)
;   (idx: Prims.nat).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Swap.Spec.array_swap_inner_invariant s0 n l bz s i j idx /\
;           ~(j < bz.q_n - 1))).
;       (* - Could not prove post-condition *)
;       idx < FStar.Seq.Base.length s /\
;       (forall (any_result: Prims.nat).
;           idx == any_result ==>
;           i < FStar.Seq.Base.length s0 /\
;           (forall (any_result: Prims.nat).
;               i == any_result ==>
;               (forall (any_result: t).
;                   FStar.Seq.Base.index s0 i == any_result ==>
;                   (forall (any_result: FStar.Seq.Base.seq t).
;                       FStar.Seq.Base.upd s idx (FStar.Seq.Base.index s0 i) == any_result ==>
;                       i + 1 >= 0))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Swap.Spec.array_swap_inner_invariant s0 n l bz s i j idx /\ ~(j < bz.q_n - 1) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Swap.Spec.array_swap_outer_invariant s0
;             n
;             l
;             bz
;             (FStar.Seq.Base.upd s idx (FStar.Seq.Base.index s0 i))
;             (i + 1) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let array_swap_inner_invariant_end’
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
      (@x8 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type U_zero))
       (HasType @x1 Prims.nat)
       (HasType @x2 Prims.nat)
       (HasType @x3 (Pulse.Lib.Swap.Spec.bezout @x1 @x2))
       (HasType @x4 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x5 (FStar.Seq.Base.seq U_zero @x0))
       (HasType @x6 Prims.nat)
       (HasType @x7 Prims.nat)
       (HasType @x8 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Swap.Spec.fst(695,2-695,4); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
       (forall ((@x9 Term))
        (! (implies
          (HasType
           @x9
           (Tm_refine_653a9e90c5712031f487c34e0633db7d @x0 @x4 @x1 @x2 @x3 @x5 @x6 @x7 @x8))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
          (and
           ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Swap.Spec.fst(691,23-691,26)
           (or
            label_1
            ;; def=FStar.Seq.Base.fsti(56,37-56,49); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
            (< (BoxInt_proj_0 @x8) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x5))))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
           (forall ((@x10 Term))
            (! (implies
              (and
               (HasType @x10 Prims.nat)
               ;; def=FStar.Seq.Base.fsti(56,31-56,32); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
               (= @x8 @x10))
              ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
              (and
               ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(691,41-691,42)
               (or
                label_2
                ;; def=FStar.Seq.Base.fsti(32,40-32,52); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                (< (BoxInt_proj_0 @x6) (BoxInt_proj_0 (FStar.Seq.Base.length U_zero @x0 @x4))))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
               (forall ((@x11 Term))
                (! (implies
                  (and
                   (HasType @x11 Prims.nat)
                   ;; def=FStar.Seq.Base.fsti(32,34-32,35); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                   (= @x6 @x11))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                  (forall ((@x12 Term))
                   (! (implies
                     (and
                      (HasType @x12 @x0)
                      ;; def=Pulse.Lib.Swap.Spec.fst(690,11-693,3); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                      (= (FStar.Seq.Base.index U_zero @x0 @x4 @x6) @x12))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                     (forall ((@x13 Term))
                      (! (implies
                        (and
                         (HasType @x13 (FStar.Seq.Base.seq U_zero @x0))
                         ;; def=Pulse.Lib.Swap.Spec.fst(691,8-691,43); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                         (=
                          (FStar.Seq.Base.upd
                           U_zero
                           @x0
                           @x5
                           @x8
                           (FStar.Seq.Base.index U_zero @x0 @x4 @x6))
                          @x13))
                        ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(692,44-692,51)
                        (or
                         label_3
                         ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                         (>=
                          (BoxInt_proj_0 (Prims.op_Addition @x6 (BoxInt 1)))
                          (BoxInt_proj_0 (BoxInt 0)))))
                       :qid @query.5)))
                    :qid @query.4)))
                 :qid @query.3))))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x9 Term))
        (! (implies
          (and
           (HasType @x9 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Swap.Spec.fst(687,4-687,50); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
           (Valid
            ;; def=Pulse.Lib.Swap.Spec.fst(687,4-687,50); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
            (Pulse.Lib.Swap.Spec.array_swap_inner_invariant @x0 @x4 @x1 @x2 @x3 @x5 @x6 @x7 @x8))
           ;; def=Pulse.Lib.Swap.Spec.fst(688,4-688,24); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
           (not
            ;; def=Pulse.Lib.Swap.Spec.fst(688,7-688,23); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
            (<
             (BoxInt_proj_0 @x7)
             (BoxInt_proj_0
              (Prims.op_Subtraction
               (Pulse.Lib.Swap.Spec.__proj__Mkbezout_t__item__q_n @x3)
               (BoxInt 1)))))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
           (forall ((@x10 Term))
            (! (implies
              (and
               (or label_4 (HasType @x10 Prims.unit))
               ;; def=Pulse.Lib.Swap.Spec.fst(692,4-692,51); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
               (or
                label_5
                ;; def=Pulse.Lib.Swap.Spec.fst(692,4-692,51); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                (Valid
                 ;; def=Pulse.Lib.Swap.Spec.fst(692,4-692,51); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                 (Pulse.Lib.Swap.Spec.array_swap_outer_invariant
                  @x0
                  @x4
                  @x1
                  @x2
                  @x3
                  (FStar.Seq.Base.upd U_zero @x0 @x5 @x8 (FStar.Seq.Base.index U_zero @x0 @x4 @x6))
                  (Prims.op_Addition @x6 (BoxInt 1))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
               (ApplyTT @x9 @x10)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Swap.Spec.fst(695,2-695,4)
                (ApplyTT @x9 @x10)))
             :qid @query.7)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x10 Term))
           (! (implies
             (HasType @x10 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x9 @x10)))
            :qid @query.8)))
         :qid @query.6))))
     :qid @query)))
  :named @query))
(set-option :rlimit 10000000)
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

; QUERY ID: (Pulse.Lib.Swap.Spec.array_swap_inner_invariant_end, 1)
; STATUS: unsat
