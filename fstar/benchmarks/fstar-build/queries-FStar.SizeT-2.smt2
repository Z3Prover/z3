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
(declare-fun FStar.SizeT.Sz (Term) Term)
; Projector
(declare-fun FStar.SizeT.Sz_@x (Term) Term)
(declare-fun FStar.SizeT.__proj__Sz__item__x (Term) Term)
(declare-fun FStar.SizeT.bound (Dummy_sort) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
; Constructor
(declare-fun FStar.SizeT.t () Term)
(declare-fun FStar.SizeT.uint_to_t (Term) Term)
(declare-fun FStar.SizeT.v (Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt64.div (Term Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_2905e4cd1a81244ae97dc5c62563e060 (Term Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
(declare-fun Tm_refine_94d25b6e0041d543efd58300424ecc37 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d31dc64f66418ea46750af0abf8cb278 (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
(declare-fun Tm_refine_f573a4c5e7fc1ceae6d417832eb909db () Term)
(declare-fun Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801 () Term)
; Discriminator definition
(define-fun is-FStar.SizeT.Sz ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 138) (= __@x0 (FStar.SizeT.Sz (FStar.SizeT.Sz_@x __@x0)))))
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
; Assumption: FStar.SizeT.t__uu___haseq
;;; Fact-ids: Name FStar.SizeT.t__uu___haseq; Namespace FStar.SizeT
(assert
 (! (Valid (Prims.hasEq U_zero FStar.SizeT.t)) :named assumption_FStar.SizeT.t__uu___haseq))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@x0 Term))
   (! (= 138 (Term_constr_id (FStar.SizeT.Sz @x0)))
    :pattern ((FStar.SizeT.Sz @x0))
    :qid constructor_distinct_FStar.SizeT.Sz))
  :named constructor_distinct_FStar.SizeT.Sz))
; Constructor distinct
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (= 131 (Term_constr_id FStar.SizeT.t)) :named constructor_distinct_FStar.SizeT.t))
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
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t)
     (HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :qid data_elim_FStar.SizeT.Sz))
  :named data_elim_FStar.SizeT.Sz))
; data constructor typing intro
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
     (HasTypeFuel @u0 (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :pattern ((HasTypeFuel @u0 (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :qid data_typing_intro_FStar.SizeT.Sz@tok))
  :named data_typing_intro_FStar.SizeT.Sz@tok))
; Equation for FStar.SizeT.fits
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(14,4-14,8); use=FStar.SizeT.fst(14,4-14,8)
  (forall ((@x0 Term))
   (! (=
     (FStar.SizeT.fits @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.eq2 U_zero Prims.bool (FStar.UInt.fits @x0 (BoxInt 64)) (BoxBool true))
       (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) @x0)))
      (Prims.b2t
       (Prims.op_LessThan @x0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid defn_equation_FStar.SizeT.fits))
  :named defn_equation_FStar.SizeT.fits))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.SizeT.fits
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(14,4-14,8); use=FStar.SizeT.fst(14,4-14,8)
  (forall ((@x0 Term))
   (! (=
     (Valid (FStar.SizeT.fits @x0))
     ;; def=FStar.SizeT.fst(15,2-16,21); use=FStar.SizeT.fst(15,2-16,21)
     (and
      ;; def=FStar.SizeT.fst(15,2-15,33); use=FStar.SizeT.fst(15,2-15,33)
      (= (FStar.UInt.fits @x0 (BoxInt 64)) (BoxBool true))
      ;; def=FStar.SizeT.fst(16,2-16,8); use=FStar.SizeT.fst(16,2-16,8)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
      ;; def=FStar.SizeT.fst(16,12-16,21); use=FStar.SizeT.fst(16,12-16,21)
      (<
       (BoxInt_proj_0 @x0)
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid equation_FStar.SizeT.fits))
  :named equation_FStar.SizeT.fits))
; Equation for FStar.SizeT.v
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(22,4-22,5); use=FStar.SizeT.fst(22,4-22,5)
  (forall ((@x0 Term))
   (! (= (FStar.SizeT.v @x0) (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)))
    :pattern ((FStar.SizeT.v @x0))
    :qid equation_FStar.SizeT.v))
  :named equation_FStar.SizeT.v))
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
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,5-12,6); use=FStar.SizeT.fst(12,5-12,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.SizeT.t) (is-FStar.SizeT.Sz @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.SizeT.t))
    :qid fuel_guarded_inversion_FStar.SizeT.t))
  :named fuel_guarded_inversion_FStar.SizeT.t))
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
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_2905e4cd1a81244ae97dc5c62563e060
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,37-167,38); use=FStar.UInt64.fsti(167,37-167,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1))))
    :qid haseqTm_refine_2905e4cd1a81244ae97dc5c62563e060))
  :named haseqTm_refine_2905e4cd1a81244ae97dc5c62563e060))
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
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_7df43cb9feb536df62477b7b30ce1682
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_7df43cb9feb536df62477b7b30ce1682))
; haseq for Tm_refine_94d25b6e0041d543efd58300424ecc37
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_94d25b6e0041d543efd58300424ecc37))
   (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
  :named haseqTm_refine_94d25b6e0041d543efd58300424ecc37))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_d31dc64f66418ea46750af0abf8cb278
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0)))
     (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0))))
    :qid haseqTm_refine_d31dc64f66418ea46750af0abf8cb278))
  :named haseqTm_refine_d31dc64f66418ea46750af0abf8cb278))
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
; haseq for Tm_refine_f573a4c5e7fc1ceae6d417832eb909db
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
   (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
  :named haseqTm_refine_f573a4c5e7fc1ceae6d417832eb909db))
; haseq for Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
   (Valid (Prims.hasEq U_zero (FStar.Ghost.erased U_zero Prims.nat))))
  :named haseqTm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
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
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (HasType FStar.SizeT.t Prims.eqtype) :named kinding_FStar.SizeT.t@tok))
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
; Lemma: FStar.SizeT.fits_at_least_16
;;; Fact-ids: Name FStar.SizeT.fits_at_least_16; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      ;; def=FStar.SizeT.fsti(23,14-23,20); use=FStar.SizeT.fst(20,4-20,20)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
      ;; def=FStar.SizeT.fsti(23,24-23,35); use=FStar.SizeT.fst(20,4-20,20)
      (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2.fuel_instrumented ZFuel (BoxInt 16)))))
     ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fst(20,4-20,20)
     (Valid
      ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fst(20,4-20,20)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_at_least_16))
  :named lemma_FStar.SizeT.fits_at_least_16))
; Lemma: FStar.SizeT.fits_lte
;;; Fact-ids: Name FStar.SizeT.fits_lte; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fst(69,4-69,12)
      (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))
      ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fst(69,4-69,12)
      (Valid
       ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fst(69,4-69,12)
       (FStar.SizeT.fits @x1)))
     ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fst(69,4-69,12)
     (Valid
      ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fst(69,4-69,12)
      (FStar.SizeT.fits @x0)))
    :pattern ((FStar.SizeT.fits @x0) (FStar.SizeT.fits @x1))
    :qid lemma_FStar.SizeT.fits_lte))
  :named lemma_FStar.SizeT.fits_lte))
; Lemma: FStar.SizeT.fits_nonneg
;;; Fact-ids: Name FStar.SizeT.fits_nonneg; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fst(18,4-18,15)
      (Valid
       ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fst(18,4-18,15)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(15,19-15,25); use=FStar.SizeT.fst(18,4-18,15)
     (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0))))
    :pattern ((FStar.SizeT.fits @x0))
    :qid lemma_FStar.SizeT.fits_nonneg))
  :named lemma_FStar.SizeT.fits_nonneg))
; Lemma: FStar.SizeT.size_uint_to_t_inj
;;; Fact-ids: Name FStar.SizeT.size_uint_to_t_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 Prims.int)
      ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fst(30,4-30,22)
      (Valid
       ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fst(30,4-30,22)
       (FStar.SizeT.fits @x0)))
     ;; def=FStar.SizeT.fsti(51,13-51,33); use=FStar.SizeT.fst(30,4-30,22)
     (= (FStar.SizeT.v (FStar.SizeT.uint_to_t @x0)) @x0))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid lemma_FStar.SizeT.size_uint_to_t_inj))
  :named lemma_FStar.SizeT.size_uint_to_t_inj))
; Lemma: FStar.SizeT.size_v_inj
;;; Fact-ids: Name FStar.SizeT.size_v_inj; Namespace FStar.SizeT
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.SizeT.t)
     ;; def=FStar.SizeT.fsti(45,13-45,33); use=FStar.SizeT.fst(29,4-29,14)
     (= (FStar.SizeT.uint_to_t (FStar.SizeT.v @x0)) @x0))
    :pattern ((FStar.SizeT.v @x0))
    :qid lemma_FStar.SizeT.size_v_inj))
  :named lemma_FStar.SizeT.size_v_inj))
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
; Projector equation
;;; Fact-ids: Name FStar.SizeT.__proj__Sz__item__x; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,26-12,27); use=FStar.SizeT.fst(12,26-12,27)
  (forall ((@x0 Term))
   (! (= (FStar.SizeT.__proj__Sz__item__x @x0) (FStar.SizeT.Sz_@x @x0))
    :pattern ((FStar.SizeT.__proj__Sz__item__x @x0))
    :qid proj_equation_FStar.SizeT.Sz_@x))
  :named proj_equation_FStar.SizeT.Sz_@x))
; Projection inverse
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@x0 Term))
   (! (= (FStar.SizeT.Sz_@x (FStar.SizeT.Sz @x0)) @x0)
    :pattern ((FStar.SizeT.Sz @x0))
    :qid projection_inverse_FStar.SizeT.Sz_@x))
  :named projection_inverse_FStar.SizeT.Sz_@x))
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
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,37-167,38); use=FStar.UInt64.fsti(167,37-167,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(169,21-169,36); use=FStar.UInt64.fsti(169,21-169,36)
      (= (Prims.op_Division (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
  :named refinement_interpretation_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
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
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(28,20-28,23); use=FStar.SizeT.fst(22,4-22,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fst(22,4-22,5)
      (Valid
       ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fst(22,4-22,5)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :qid refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
  :named refinement_interpretation_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,14-167,29); use=FStar.UInt64.fsti(167,14-167,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(167,19-167,27); use=FStar.UInt64.fsti(167,19-167,27)
      (not (= (FStar.UInt64.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37))
    :qid refinement_interpretation_Tm_refine_94d25b6e0041d543efd58300424ecc37))
  :named refinement_interpretation_Tm_refine_94d25b6e0041d543efd58300424ecc37))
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
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(26,4-26,13)
      (= (FStar.SizeT.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x2)))
    :qid refinement_interpretation_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
  :named refinement_interpretation_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,25-12,54); use=FStar.SizeT.fst(12,25-12,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(12,36-12,51)
      (<
       (BoxInt_proj_0 (FStar.UInt64.v @x1))
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
    :qid refinement_interpretation_Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
  :named refinement_interpretation_Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(10,12-10,41); use=FStar.SizeT.fst(10,12-10,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Ghost.erased U_zero Prims.nat))
      ;; def=FStar.SizeT.fst(10,27-10,39); use=FStar.SizeT.fst(10,27-10,39)
      (>=
       (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat @x1))
       (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
    :qid refinement_interpretation_Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
  :named refinement_interpretation_Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,37-167,38); use=FStar.UInt64.fsti(167,37-167,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
  :named refinement_kinding_Tm_refine_2905e4cd1a81244ae97dc5c62563e060))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_7df43cb9feb536df62477b7b30ce1682 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! (HasType Tm_refine_94d25b6e0041d543efd58300424ecc37 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_94d25b6e0041d543efd58300424ecc37))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
  :named refinement_kinding_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_f573a4c5e7fc1ceae6d417832eb909db (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
; subterm ordering
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,20-12,22); use=FStar.SizeT.fst(12,20-12,22)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.SizeT.Sz @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.SizeT.Sz @x1) FStar.SizeT.t))
    :qid subterm_ordering_FStar.SizeT.Sz))
  :named subterm_ordering_FStar.SizeT.Sz))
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
;;; Fact-ids: Name FStar.SizeT.__proj__Sz__item__x; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,26-12,27); use=FStar.SizeT.fst(12,26-12,27)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.SizeT.t)
     (HasType (FStar.SizeT.__proj__Sz__item__x @x0) Tm_refine_f573a4c5e7fc1ceae6d417832eb909db))
    :pattern ((FStar.SizeT.__proj__Sz__item__x @x0))
    :qid typing_FStar.SizeT.__proj__Sz__item__x))
  :named typing_FStar.SizeT.__proj__Sz__item__x))
; free var typing
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(10,4-10,9); use=FStar.SizeT.fst(10,4-10,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.bound @u0) Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801)
    :pattern ((FStar.SizeT.bound @u0))
    :qid typing_FStar.SizeT.bound))
  :named typing_FStar.SizeT.bound))
; free var typing
;;; Fact-ids: Name FStar.SizeT.fits; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(14,4-14,8); use=FStar.SizeT.fst(14,4-14,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (FStar.SizeT.fits @x0) Prims.prop))
    :pattern ((FStar.SizeT.fits @x0))
    :qid typing_FStar.SizeT.fits))
  :named typing_FStar.SizeT.fits))
; free var typing
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(26,4-26,13); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@x0 Term))
   (! (implies
     (and
      ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(26,4-26,13)
      (Valid
       ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(26,4-26,13)
       (FStar.SizeT.fits @x0))
      (HasType @x0 Prims.int))
     (HasType (FStar.SizeT.uint_to_t @x0) (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0)))
    :pattern ((FStar.SizeT.uint_to_t @x0))
    :qid typing_FStar.SizeT.uint_to_t))
  :named typing_FStar.SizeT.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(22,4-22,5); use=FStar.SizeT.fst(22,4-22,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.SizeT.t)
     (HasType (FStar.SizeT.v @x0) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.v @x0))
    :qid typing_FStar.SizeT.v))
  :named typing_FStar.SizeT.v))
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
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.div; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(167,4-167,7); use=FStar.UInt64.fsti(167,4-167,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37))
     (HasType (FStar.UInt64.div @x0 @x1) (Tm_refine_2905e4cd1a81244ae97dc5c62563e060 @x0 @x1)))
    :pattern ((FStar.UInt64.div @x0 @x1))
    :qid typing_FStar.UInt64.div))
  :named typing_FStar.UInt64.div))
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
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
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
(declare-fun Tm_refine_07c09e516188b436a0440e69f7230884 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_07c09e516188b436a0440e69f7230884 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_07c09e516188b436a0440e69f7230884))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(128,14-128,29); use=FStar.SizeT.fst(75,4-75,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_07c09e516188b436a0440e69f7230884)
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(128,19-128,27); use=FStar.SizeT.fst(75,4-75,7)
      (not (= (FStar.SizeT.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_07c09e516188b436a0440e69f7230884))
    :qid refinement_interpretation_Tm_refine_07c09e516188b436a0440e69f7230884))
  :named refinement_interpretation_Tm_refine_07c09e516188b436a0440e69f7230884))
; haseq for Tm_refine_07c09e516188b436a0440e69f7230884
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_07c09e516188b436a0440e69f7230884))
   (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
  :named haseqTm_refine_07c09e516188b436a0440e69f7230884))

; Encoding query formula : forall (x: FStar.SizeT.t) (y: b: FStar.SizeT.t{FStar.SizeT.v b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v x / FStar.SizeT.v y = FStar.SizeT.v pure_result ==> p pure_result) ==>
;     (FStar.UInt64.v y.x < FStar.SizeT.bound ==> FStar.UInt64.v y.x <> 0) /\
;     (forall (return_val: b: FStar.UInt64.t{FStar.UInt64.v b <> 0}).
;         return_val == y.x ==>
;         (forall (pure_result: FStar.UInt64.t).
;             FStar.UInt64.v x.x / FStar.UInt64.v y.x = FStar.UInt64.v pure_result ==>
;             FStar.UInt64.div x.x y.x == pure_result ==>
;             (FStar.UInt.size (FStar.UInt64.v x.x) 64 ==> FStar.UInt64.v x.x >= 0) /\
;             (forall (return_val: Prims.nat).
;                 return_val == FStar.UInt64.v x.x ==>
;                 (FStar.UInt.size (FStar.UInt64.v y.x) 64 ==> FStar.UInt64.v y.x > 0) /\
;                 (forall (return_val: Prims.pos).
;                     return_val == FStar.UInt64.v y.x ==>
;                     (forall (pure_result: Prims.unit).
;                         FStar.UInt64.v x.x / FStar.UInt64.v y.x <= FStar.UInt64.v x.x ==>
;                         FStar.UInt64.v pure_result < FStar.SizeT.bound /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.UInt64.v pure_result < FStar.SizeT.bound ==>
;                             FStar.UInt64.v pure_result < FStar.SizeT.bound /\
;                             (forall (any_result: FStar.UInt64.t).
;                                 pure_result == any_result ==>
;                                 (forall (any_result: FStar.SizeT.t).
;                                     FStar.SizeT.Sz pure_result == any_result ==>
;                                     (FStar.UInt.size (FStar.UInt64.v any_result.x) 64 ==>
;                                       FStar.UInt64.v any_result.x >= 0) /\
;                                     (forall (return_val: Prims.nat).
;                                         return_val == FStar.UInt64.v any_result.x ==>
;                                         (FStar.UInt.size (FStar.UInt64.v x.x) 64 ==>
;                                           FStar.UInt64.v x.x >= 0) /\
;                                         (forall (return_val: Prims.nat).
;                                             return_val == FStar.UInt64.v x.x ==>
;                                             FStar.UInt64.v any_result.x <= FStar.UInt64.v x.x /\
;                                             FStar.SizeT.fits (FStar.UInt64.v x.x) /\
;                                             (forall (pure_result: Prims.unit).
;                                                 FStar.SizeT.fits (FStar.UInt64.v any_result.x) ==>
;                                                 (forall (any_result: FStar.SizeT.t).
;                                                     any_result ==
;                                                     FStar.SizeT.Sz (FStar.UInt64.div x.x y.x) ==>
;                                                     (forall (return_val: FStar.SizeT.t).
;                                                         return_val == any_result ==> p return_val)))
;                                         ))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let div’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 Tm_refine_07c09e516188b436a0440e69f7230884))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(75,13-81,5)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(130,21-130,36); use=FStar.SizeT.fst(75,13-81,5)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(130,21-130,36); use=FStar.SizeT.fst(75,13-81,5)
               (= (Prims.op_Division (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)) (FStar.SizeT.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(75,13-81,5)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(75,13-81,5)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(75,13-81,5)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(75,13-81,5)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(75,13-81,5)
         (and
          (implies
           ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(76,26-76,29)
           (<
            (BoxInt_proj_0 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1)))
            (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))
           ;; def=FStar.UInt64.fsti(167,19-167,27); use=FStar.SizeT.fst(76,26-76,29)
           (or
            label_3
            ;; def=FStar.UInt64.fsti(167,19-167,27); use=FStar.SizeT.fst(76,26-76,29)
            (not (= (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1)) (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(75,13-81,5)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_94d25b6e0041d543efd58300424ecc37)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(75,13-81,5)
              (= @x3 (FStar.SizeT.__proj__Sz__item__x @x1)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(76,18-76,21)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt64.t Dummy_value))
                 ;; def=FStar.UInt64.fsti(169,21-169,36); use=FStar.SizeT.fst(76,18-76,21)
                 (=
                  (Prims.op_Division
                   (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0))
                   (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1)))
                  (FStar.UInt64.v @x4))
                 ;; def=FStar.SizeT.fst(76,6-76,29); use=FStar.SizeT.fst(76,6-76,29)
                 (=
                  (FStar.UInt64.div
                   (FStar.SizeT.__proj__Sz__item__x @x0)
                   (FStar.SizeT.__proj__Sz__item__x @x1))
                  @x4))
                ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(75,13-81,5)
                (and
                 (implies
                  ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(77,34-77,45)
                  (Valid
                   ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(77,34-77,45)
                   (FStar.UInt.size
                    (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0))
                    (BoxInt 64)))
                  ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(77,34-77,45)
                  (or
                   label_4
                   ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(77,34-77,45)
                   (>=
                    (BoxInt_proj_0 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)))
                    (BoxInt_proj_0 (BoxInt 0)))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(75,13-81,5)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Prims.nat)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(75,13-81,5)
                     (= @x5 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0))))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(75,13-81,5)
                    (and
                     (implies
                      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(77,46-77,57)
                      (Valid
                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(77,46-77,57)
                       (FStar.UInt.size
                        (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1))
                        (BoxInt 64)))
                      ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fst(77,46-77,57)
                      (or
                       label_5
                       ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fst(77,46-77,57)
                       (>
                        (BoxInt_proj_0 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1)))
                        (BoxInt_proj_0 (BoxInt 0)))))
                     ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(75,13-81,5)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType @x6 Prims.pos)
                         ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(75,13-81,5)
                         (= @x6 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1))))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(77,17-77,33)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Prims.unit)
                            ;; def=FStar.Math.Lib.fst(33,46-33,58); use=FStar.SizeT.fst(77,17-77,33)
                            (<=
                             (BoxInt_proj_0
                              (Prims.op_Division
                               (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0))
                               (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1))))
                             (BoxInt_proj_0 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)))))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fst(78,2-78,8)
                           (and
                            ;; def=FStar.SizeT.fst(78,9-78,30); use=FStar.SizeT.fst(78,2-78,8)
                            (or
                             label_6
                             ;; def=FStar.SizeT.fst(78,9-78,30); use=FStar.SizeT.fst(78,2-78,8)
                             (<
                              (BoxInt_proj_0 (FStar.UInt64.v @x4))
                              (BoxInt_proj_0
                               (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(78,2-78,8)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Prims.unit)
                                ;; def=FStar.SizeT.fst(78,9-78,30); use=FStar.SizeT.fst(78,2-78,8)
                                (<
                                 (BoxInt_proj_0 (FStar.UInt64.v @x4))
                                 (BoxInt_proj_0
                                  (FStar.Ghost.reveal
                                   U_zero
                                   Prims.nat
                                   (FStar.SizeT.bound Dummy_value)))))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(75,13-81,5)
                               (and
                                ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(79,15-79,20)
                                (or
                                 label_7
                                 ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(79,15-79,20)
                                 (<
                                  (BoxInt_proj_0 (FStar.UInt64.v @x4))
                                  (BoxInt_proj_0
                                   (FStar.Ghost.reveal
                                    U_zero
                                    Prims.nat
                                    (FStar.SizeT.bound Dummy_value)))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fst(75,13-81,5)
                                (forall ((@x9 Term))
                                 (! (implies
                                   (and
                                    (HasType @x9 (FStar.UInt64.t Dummy_value))
                                    ;; def=FStar.SizeT.fst(12,26-76,11); use=FStar.SizeT.fst(75,13-81,5)
                                    (= @x4 @x9))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fst(75,13-81,5)
                                   (forall ((@x10 Term))
                                    (! (implies
                                      (and
                                       (HasType @x10 FStar.SizeT.t)
                                       ;; def=FStar.SizeT.fst(79,6-79,20); use=FStar.SizeT.fst(79,6-79,20)
                                       (= (FStar.SizeT.Sz @x4) @x10))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(75,13-81,5)
                                      (and
                                       (implies
                                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(80,11-80,24)
                                        (Valid
                                         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(80,11-80,24)
                                         (FStar.UInt.size
                                          (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x10))
                                          (BoxInt 64)))
                                        ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(80,11-80,24)
                                        (or
                                         label_8
                                         ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(80,11-80,24)
                                         (>=
                                          (BoxInt_proj_0
                                           (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x10)))
                                          (BoxInt_proj_0 (BoxInt 0)))))
                                       ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(75,13-81,5)
                                       (forall ((@x11 Term))
                                        (! (implies
                                          (and
                                           (HasType @x11 Prims.nat)
                                           ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(75,13-81,5)
                                           (=
                                            @x11
                                            (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x10))))
                                          ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(75,13-81,5)
                                          (and
                                           (implies
                                            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(80,25-80,36)
                                            (Valid
                                             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(80,25-80,36)
                                             (FStar.UInt.size
                                              (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0))
                                              (BoxInt 64)))
                                            ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(80,25-80,36)
                                            (or
                                             label_9
                                             ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(80,25-80,36)
                                             (>=
                                              (BoxInt_proj_0
                                               (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)))
                                              (BoxInt_proj_0 (BoxInt 0)))))
                                           ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(75,13-81,5)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (and
                                               (HasType @x12 Prims.nat)
                                               ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(75,13-81,5)
                                               (=
                                                @x12
                                                (FStar.UInt64.v
                                                 (FStar.SizeT.__proj__Sz__item__x @x0))))
                                              ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fst(80,2-80,10)
                                              (and
                                               ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fst(80,2-80,10)
                                               (or
                                                label_10
                                                ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fst(80,2-80,10)
                                                (<=
                                                 (BoxInt_proj_0
                                                  (FStar.UInt64.v
                                                   (FStar.SizeT.__proj__Sz__item__x @x10)))
                                                 (BoxInt_proj_0
                                                  (FStar.UInt64.v
                                                   (FStar.SizeT.__proj__Sz__item__x @x0)))))
                                               ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fst(80,2-80,10)
                                               (or
                                                label_11
                                                ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fst(80,2-80,10)
                                                (Valid
                                                 ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fst(80,2-80,10)
                                                 (FStar.SizeT.fits
                                                  (FStar.UInt64.v
                                                   (FStar.SizeT.__proj__Sz__item__x @x0)))))
                                               ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(80,2-80,10)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x13 Prims.unit)
                                                   ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fst(80,2-80,10)
                                                   (Valid
                                                    ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fst(80,2-80,10)
                                                    (FStar.SizeT.fits
                                                     (FStar.UInt64.v
                                                      (FStar.SizeT.__proj__Sz__item__x @x10)))))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fst(75,13-81,5)
                                                  (forall ((@x14 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x14 FStar.SizeT.t)
                                                      ;; def=FStar.SizeT.fst(75,13-81,5); use=FStar.SizeT.fst(75,13-81,5)
                                                      (=
                                                       @x14
                                                       (FStar.SizeT.Sz
                                                        (FStar.UInt64.div
                                                         (FStar.SizeT.__proj__Sz__item__x @x0)
                                                         (FStar.SizeT.__proj__Sz__item__x @x1)))))
                                                     ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType @x15 FStar.SizeT.t)
                                                         ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                                                         (= @x15 @x14))
                                                        ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                        (Valid
                                                         ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                                                         (ApplyTT @x2 @x15)))
                                                       :qid @query.15)))
                                                    :qid @query.14)))
                                                 :qid @query.13))))
                                             :qid @query.12))))
                                         :qid @query.11))))
                                     :qid @query.10)))
                                  :qid @query.9))))
                              :qid @query.8))))
                          :qid @query.7)))
                       :qid @query.6))))
                   :qid @query.5))))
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

; QUERY ID: (FStar.SizeT.div, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(134,13-134,28); use=FStar.SizeT.fsti(134,13-134,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
      (Valid
       ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
    :qid refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
  :named refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; haseq for Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
(declare-fun Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.SizeT.fsti(134,29-134,54); use=FStar.SizeT.fsti(134,29-134,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
      (Valid
       ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
       (FStar.SizeT.fits @x1))
      ;; def=FStar.SizeT.fsti(134,46-134,52); use=FStar.SizeT.fsti(134,46-134,52)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
    :qid refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
  :named refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; haseq for Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_22b4a92a9622dfdc9eec89b3ee40778b))


; Encoding query formula : forall (a: Prims.int{FStar.SizeT.fits a}) (b: Prims.int{FStar.SizeT.fits b /\ b <> 0}).
;   (* - Could not prove post-condition *)
;   (FStar.SizeT.fits b /\ b <> 0 ==> b <> 0) /\
;   (forall (any_result: b: Prims.int{FStar.SizeT.fits b /\ b <> 0}).
;       b == any_result ==>
;       (forall (any_result: Prims.int).
;           a / b == any_result ==>
;           (forall (any_result: Prims.int).
;               a / b * b == any_result ==>
;               (forall (any_result: Prims.int).
;                   a - a / b * b == any_result ==>
;                   any_result >= 0 /\
;                   (forall (any_result: Prims.int).
;                       any_result == any_result ==>
;                       (FStar.SizeT.fits a ==> a >= 0) /\
;                       (forall (any_result: a: Prims.int{FStar.SizeT.fits a}).
;                           a == any_result ==>
;                           any_result <= a /\ FStar.SizeT.fits a /\
;                           (forall (pure_result: Prims.unit).
;                               FStar.SizeT.fits any_result ==>
;                               any_result >= 0 /\ FStar.SizeT.fits any_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mod_spec’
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
       (HasType @x0 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
       (HasType @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
      ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(134,79-137,5)
      (and
       (implies
        ;; def=FStar.SizeT.fsti(134,36-134,52); use=FStar.SizeT.fsti(135,20-135,21)
        (and
         ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(135,20-135,21)
         (Valid
          ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(135,20-135,21)
          (FStar.SizeT.fits @x1))
         ;; def=FStar.SizeT.fsti(134,46-134,52); use=FStar.SizeT.fsti(135,20-135,21)
         (not (= @x1 (BoxInt 0))))
        ;; def=Prims.fst(648,22-648,28); use=FStar.SizeT.fsti(135,20-135,21)
        (or
         label_1
         ;; def=Prims.fst(648,22-648,28); use=FStar.SizeT.fsti(135,20-135,21)
         (not (= @x1 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fsti(134,79-137,5)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b)
           ;; def=FStar.SizeT.fsti(134,79-137,5); use=FStar.SizeT.fsti(134,79-137,5)
           (= @x1 @x2))
          ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fsti(134,79-137,5)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.int)
              ;; def=FStar.SizeT.fsti(134,79-137,5); use=FStar.SizeT.fsti(134,79-137,5)
              (= (Prims.op_Division @x0 @x1) @x3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fsti(134,79-137,5)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.int)
                 ;; def=FStar.SizeT.fsti(134,79-137,5); use=FStar.SizeT.fsti(134,79-137,5)
                 (= (Prims.op_Star (Prims.op_Division @x0 @x1) @x1) @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fsti(134,79-137,5)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 Prims.int)
                    ;; def=FStar.SizeT.fsti(135,6-135,27); use=FStar.SizeT.fsti(135,6-135,27)
                    (=
                     (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1))
                     @x5))
                   ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(134,79-137,5)
                   (and
                    ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(136,11-136,14)
                    (or
                     label_2
                     ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(136,11-136,14)
                     (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fsti(134,79-137,5)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.int)
                        ;; def=FStar.SizeT.fsti(108,14-135,9); use=FStar.SizeT.fsti(134,79-137,5)
                        (= @x5 @x6))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(134,79-137,5)
                       (and
                        (implies
                         ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(136,15-136,16)
                         (Valid
                          ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(136,15-136,16)
                          (FStar.SizeT.fits @x0))
                         ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(136,15-136,16)
                         (or
                          label_3
                          ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(136,15-136,16)
                          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fsti(134,79-137,5)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
                            ;; def=FStar.SizeT.fsti(108,16-134,15); use=FStar.SizeT.fsti(134,79-137,5)
                            (= @x0 @x7))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fsti(136,2-136,10)
                           (and
                            ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fsti(136,2-136,10)
                            (or
                             label_4
                             ;; def=FStar.SizeT.fsti(109,13-109,19); use=FStar.SizeT.fsti(136,2-136,10)
                             (<= (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x0)))
                            ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(136,2-136,10)
                            (or
                             label_5
                             ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(136,2-136,10)
                             (Valid
                              ;; def=FStar.SizeT.fsti(109,23-109,29); use=FStar.SizeT.fsti(136,2-136,10)
                              (FStar.SizeT.fits @x0)))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(136,2-136,10)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Prims.unit)
                                ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(136,2-136,10)
                                (Valid
                                 ;; def=FStar.SizeT.fsti(110,11-110,19); use=FStar.SizeT.fsti(136,2-136,10)
                                 (FStar.SizeT.fits @x5)))
                               ;; def=FStar.SizeT.fsti(134,69-134,75); use=FStar.SizeT.fsti(137,2-137,5)
                               (and
                                ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(137,2-137,5)
                                (or
                                 label_6
                                 ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(137,2-137,5)
                                 (>= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (BoxInt 0))))
                                ;; def=FStar.SizeT.fsti(134,69-134,75); use=FStar.SizeT.fsti(137,2-137,5)
                                (or
                                 label_7
                                 ;; def=FStar.SizeT.fsti(134,69-134,75); use=FStar.SizeT.fsti(137,2-137,5)
                                 (Valid
                                  ;; def=FStar.SizeT.fsti(134,69-134,75); use=FStar.SizeT.fsti(137,2-137,5)
                                  (FStar.SizeT.fits @x5)))))
                              :qid @query.7))))
                          :qid @query.6))))
                      :qid @query.5))))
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

; QUERY ID: (FStar.SizeT.mod_spec, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_07c09e516188b436a0440e69f7230884 () Term)
(declare-fun Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 () Term)
; haseq for Tm_refine_07c09e516188b436a0440e69f7230884
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_07c09e516188b436a0440e69f7230884))
   (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
  :named haseqTm_refine_07c09e516188b436a0440e69f7230884))
; haseq for Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(128,14-128,29); use=FStar.SizeT.fst(75,4-75,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_07c09e516188b436a0440e69f7230884)
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(128,19-128,27); use=FStar.SizeT.fst(75,4-75,7)
      (not (= (FStar.SizeT.v @x1) (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_07c09e516188b436a0440e69f7230884))
    :qid refinement_interpretation_Tm_refine_07c09e516188b436a0440e69f7230884))
  :named refinement_interpretation_Tm_refine_07c09e516188b436a0440e69f7230884))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,13-134,28); use=FStar.SizeT.fsti(134,13-134,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
      (Valid
       ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(134,20-134,26)
       (FStar.SizeT.fits @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
    :qid refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
  :named refinement_interpretation_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.div; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_07c09e516188b436a0440e69f7230884 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_07c09e516188b436a0440e69f7230884))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: FStar.SizeT.t) (b: FStar.SizeT.t{FStar.SizeT.v b <> 0}) (c: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   Prims.hasEq Prims.nat /\
;   (forall (any_result: Type0).
;       Prims.nat == any_result ==>
;       (forall (pure_result: Prims.nat).
;           FStar.SizeT.fits pure_result ==>
;           FStar.SizeT.v a == pure_result ==>
;           (FStar.SizeT.v a >= 0 ==> FStar.SizeT.fits (FStar.SizeT.v a)) /\
;           (forall (return_val: a: Prims.int{FStar.SizeT.fits a}).
;               return_val == FStar.SizeT.v a ==>
;               FStar.SizeT.v a == return_val ==>
;               (forall (pure_result: Prims.nat).
;                   FStar.SizeT.fits pure_result ==>
;                   FStar.SizeT.v b == pure_result ==>
;                   FStar.SizeT.v b >= 0 ==>
;                   FStar.SizeT.fits (FStar.SizeT.v b) /\ FStar.SizeT.v b <> 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.rem’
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
   ;; def=FStar.SizeT.fsti(142,0-144,49); use=FStar.SizeT.fsti(142,0-144,49)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.SizeT.t)
       (HasType @x1 Tm_refine_07c09e516188b436a0440e69f7230884)
       (HasType @x2 FStar.SizeT.t))
      ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(142,11-142,38)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(144,21-144,29)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(142,11-142,38)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(142,11-142,38)
         (Prims.hasEq U_zero Prims.nat)))
       ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fsti(142,11-142,38)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_type U_zero))
           ;; def=Prims.fst(556,31-556,32); use=FStar.SizeT.fsti(142,11-142,38)
           (= Prims.nat @x3))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(142,11-142,38)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.nat)
              ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(142,11-142,38)
              (Valid
               ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(142,11-142,38)
               (FStar.SizeT.fits @x4))
              ;; def=FStar.SizeT.fsti(134,13-144,35); use=FStar.SizeT.fsti(142,11-142,38)
              (= (FStar.SizeT.v @x0) @x4))
             ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(142,11-142,38)
             (and
              (implies
               ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(142,11-142,38)
               (>= (BoxInt_proj_0 (FStar.SizeT.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
               ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(144,30-144,35)
               (or
                label_2
                ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(142,11-142,38)
                (Valid
                 ;; def=FStar.SizeT.fsti(134,20-134,26); use=FStar.SizeT.fsti(142,11-142,38)
                 (FStar.SizeT.fits (FStar.SizeT.v @x0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(142,11-142,38)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(142,11-142,38)
                  (= @x5 (FStar.SizeT.v @x0))
                  ;; def=FStar.SizeT.fsti(134,14-144,35); use=FStar.SizeT.fsti(142,11-142,38)
                  (= (FStar.SizeT.v @x0) @x5))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(142,11-142,38)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.nat)
                     ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(142,11-142,38)
                     (Valid
                      ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(142,11-142,38)
                      (FStar.SizeT.fits @x6))
                     ;; def=FStar.SizeT.fsti(134,29-144,41); use=FStar.SizeT.fsti(142,11-142,38)
                     (= (FStar.SizeT.v @x1) @x6)
                     ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(142,11-142,38)
                     (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0))))
                    ;; def=FStar.SizeT.fsti(134,36-134,52); use=FStar.SizeT.fsti(142,11-142,38)
                    (and
                     ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(144,36-144,41)
                     (or
                      label_3
                      ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(142,11-142,38)
                      (Valid
                       ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(142,11-142,38)
                       (FStar.SizeT.fits (FStar.SizeT.v @x1))))
                     ;; def=FStar.SizeT.fsti(134,46-134,52); use=FStar.SizeT.fsti(144,36-144,41)
                     (or
                      label_4
                      ;; def=FStar.SizeT.fsti(134,46-134,52); use=FStar.SizeT.fsti(142,11-142,38)
                      (not (= (FStar.SizeT.v @x1) (BoxInt 0))))))
                   :qid @query.4)))
                :qid @query.3))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.rem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.SizeT.mod_spec (Term Term) Term)
(declare-fun FStar.UInt.mod (Term Term Term) Term)
(declare-fun FStar.UInt64.rem (Term Term) Term)
(declare-fun Tm_refine_06f2bf4950bb76094f7b7f43daea2409 (Term Term) Term)
(declare-fun Tm_refine_0722e9115d2a1be8d90527397d01011c (Term) Term)
(declare-fun Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b () Term)
; Equation for FStar.SizeT.mod_spec
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,4-134,12); use=FStar.SizeT.fsti(134,4-134,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.SizeT.mod_spec @x0 @x1)
     (Prims.op_Subtraction @x0 (Prims.op_Star (Prims.op_Division @x0 @x1) @x1)))
    :pattern ((FStar.SizeT.mod_spec @x0 @x1))
    :qid equation_FStar.SizeT.mod_spec))
  :named equation_FStar.SizeT.mod_spec))
; Equation for FStar.UInt.mod
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.mod @x0 @x1 @x2)
     (Prims.op_Subtraction @x1 (Prims.op_Star (Prims.op_Division @x1 @x2) @x2)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.mod))
  :named equation_FStar.UInt.mod))
; haseq for Tm_refine_06f2bf4950bb76094f7b7f43daea2409
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,37-176,38); use=FStar.UInt64.fsti(176,37-176,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1))))
    :qid haseqTm_refine_06f2bf4950bb76094f7b7f43daea2409))
  :named haseqTm_refine_06f2bf4950bb76094f7b7f43daea2409))
; haseq for Tm_refine_0722e9115d2a1be8d90527397d01011c
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt.uint_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0))))
    :qid haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
  :named haseqTm_refine_0722e9115d2a1be8d90527397d01011c))
; haseq for Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,37-176,38); use=FStar.UInt64.fsti(176,37-176,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(178,21-178,53); use=FStar.UInt64.fsti(178,21-178,53)
      (= (FStar.UInt.mod (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
  :named refinement_interpretation_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt.uint_t @x2))
      ;; def=FStar.UInt.fsti(142,42-142,48); use=FStar.UInt.fsti(142,42-142,48)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x2)))
    :qid refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_interpretation_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,29-134,54); use=FStar.SizeT.fsti(134,29-134,54)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
      (Valid
       ;; def=FStar.SizeT.fsti(134,36-134,42); use=FStar.SizeT.fsti(134,36-134,42)
       (FStar.SizeT.fits @x1))
      ;; def=FStar.SizeT.fsti(134,46-134,52); use=FStar.SizeT.fsti(134,46-134,52)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
    :qid refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
  :named refinement_interpretation_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,37-176,38); use=FStar.UInt64.fsti(176,37-176,38)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
  :named refinement_kinding_Tm_refine_06f2bf4950bb76094f7b7f43daea2409))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.div; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(142,30-142,50); use=FStar.UInt.fsti(142,30-142,50)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
  :named refinement_kinding_Tm_refine_0722e9115d2a1be8d90527397d01011c))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
; free var typing
;;; Fact-ids: Name FStar.SizeT.mod_spec; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(134,4-134,12); use=FStar.SizeT.fsti(134,4-134,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Tm_refine_bbe05aa8553d3ed62d288f045d6a96b1)
      (HasType @x1 Tm_refine_22b4a92a9622dfdc9eec89b3ee40778b))
     (HasType (FStar.SizeT.mod_spec @x0 @x1) Tm_refine_7df43cb9feb536df62477b7b30ce1682))
    :pattern ((FStar.SizeT.mod_spec @x0 @x1))
    :qid typing_FStar.SizeT.mod_spec))
  :named typing_FStar.SizeT.mod_spec))
; free var typing
;;; Fact-ids: Name FStar.UInt.mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(161,4-161,7); use=FStar.UInt.fsti(161,4-161,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (Tm_refine_0722e9115d2a1be8d90527397d01011c @x0)))
     (HasType (FStar.UInt.mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.mod))
  :named typing_FStar.UInt.mod))
; free var typing
;;; Fact-ids: Name FStar.UInt64.rem; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(176,4-176,7); use=FStar.UInt64.fsti(176,4-176,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 Tm_refine_94d25b6e0041d543efd58300424ecc37))
     (HasType (FStar.UInt64.rem @x0 @x1) (Tm_refine_06f2bf4950bb76094f7b7f43daea2409 @x0 @x1)))
    :pattern ((FStar.UInt64.rem @x0 @x1))
    :qid typing_FStar.UInt64.rem))
  :named typing_FStar.UInt64.rem))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)



; Encoding query formula : forall (x: FStar.SizeT.t) (y: b: FStar.SizeT.t{FStar.SizeT.v b <> 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.mod_spec (FStar.SizeT.v x) (FStar.SizeT.v y) = FStar.SizeT.v pure_result ==>
;         p pure_result) ==>
;     (FStar.UInt64.v y.x < FStar.SizeT.bound ==> FStar.UInt64.v y.x <> 0) /\
;     (forall (return_val: b: FStar.UInt64.t{FStar.UInt64.v b <> 0}).
;         return_val == y.x ==>
;         (forall (pure_result: FStar.UInt64.t).
;             FStar.UInt.mod (FStar.UInt64.v x.x) (FStar.UInt64.v y.x) = FStar.UInt64.v pure_result ==>
;             FStar.UInt64.rem x.x y.x == pure_result ==>
;             FStar.UInt64.v (FStar.UInt64.rem x.x y.x) < FStar.SizeT.bound /\
;             (forall (return_val: x: FStar.UInt64.t{FStar.UInt64.v x < FStar.SizeT.bound}).
;                 return_val == FStar.UInt64.rem x.x y.x ==>
;                 FStar.UInt64.rem x.x y.x == return_val ==>
;                 (forall (any_result: FStar.SizeT.t).
;                     any_result == FStar.SizeT.Sz (FStar.UInt64.rem x.x y.x) ==>
;                     (forall (return_val: FStar.SizeT.t). return_val == any_result ==> p return_val))
;             )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rem’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 Tm_refine_07c09e516188b436a0440e69f7230884))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(83,14-83,35)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(144,21-144,47); use=FStar.SizeT.fst(83,14-83,35)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(144,21-144,47); use=FStar.SizeT.fst(83,14-83,35)
               (= (FStar.SizeT.mod_spec (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)) (FStar.SizeT.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(83,14-83,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(83,14-83,35)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(83,14-83,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(83,14-83,35)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(83,14-83,35)
         (and
          (implies
           ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(83,32-83,35)
           (<
            (BoxInt_proj_0 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1)))
            (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))))
           ;; def=FStar.UInt64.fsti(176,19-176,27); use=FStar.SizeT.fst(83,32-83,35)
           (or
            label_3
            ;; def=FStar.UInt64.fsti(176,19-176,27); use=FStar.SizeT.fst(83,32-83,35)
            (not (= (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1)) (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(83,14-83,35)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_94d25b6e0041d543efd58300424ecc37)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(83,14-83,35)
              (= @x3 (FStar.SizeT.__proj__Sz__item__x @x1)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(83,24-83,27)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.UInt64.t Dummy_value))
                 ;; def=FStar.UInt64.fsti(178,21-178,53); use=FStar.SizeT.fst(83,24-83,27)
                 (=
                  (FStar.UInt.mod
                   (BoxInt 64)
                   (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0))
                   (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x1)))
                  (FStar.UInt64.v @x4))
                 ;; def=FStar.SizeT.fst(12,25-83,35); use=FStar.SizeT.fst(83,14-83,35)
                 (=
                  (FStar.UInt64.rem
                   (FStar.SizeT.__proj__Sz__item__x @x0)
                   (FStar.SizeT.__proj__Sz__item__x @x1))
                  @x4))
                ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(83,14-83,35)
                (and
                 ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(83,20-83,35)
                 (or
                  label_4
                  ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(83,20-83,35)
                  (<
                   (BoxInt_proj_0
                    (FStar.UInt64.v
                     (FStar.UInt64.rem
                      (FStar.SizeT.__proj__Sz__item__x @x0)
                      (FStar.SizeT.__proj__Sz__item__x @x1))))
                   (BoxInt_proj_0
                    (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(83,14-83,35)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(83,14-83,35)
                     (=
                      @x5
                      (FStar.UInt64.rem
                       (FStar.SizeT.__proj__Sz__item__x @x0)
                       (FStar.SizeT.__proj__Sz__item__x @x1)))
                     ;; def=FStar.SizeT.fst(12,26-83,35); use=FStar.SizeT.fst(83,14-83,35)
                     (=
                      (FStar.UInt64.rem
                       (FStar.SizeT.__proj__Sz__item__x @x0)
                       (FStar.SizeT.__proj__Sz__item__x @x1))
                      @x5))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fst(83,14-83,35)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 FStar.SizeT.t)
                        ;; def=FStar.SizeT.fst(83,14-83,35); use=FStar.SizeT.fst(83,14-83,35)
                        (=
                         @x6
                         (FStar.SizeT.Sz
                          (FStar.UInt64.rem
                           (FStar.SizeT.__proj__Sz__item__x @x0)
                           (FStar.SizeT.__proj__Sz__item__x @x1)))))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 FStar.SizeT.t)
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (= @x7 @x6))
                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                          (Valid
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (ApplyTT @x2 @x7)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5))))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.rem, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t) (z: Prims.bool).
;   (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.eq’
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
   ;; def=FStar.SizeT.fsti(147,0-149,39); use=FStar.SizeT.fsti(147,0-149,39)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t) (HasType @x2 Prims.bool))
      ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(149,33-149,34)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(147,12-147,26)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(147,12-147,26)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (FStar.SizeT.eq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.eq (Term Term Term) Term)
(declare-fun FStar.UInt64.eq (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
; Equation for FStar.UInt.eq
;;; Fact-ids: Name FStar.UInt.eq; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(165,4-165,6); use=FStar.UInt.fsti(165,4-165,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.eq @x0 @x1 @x2) (Prims.op_Equality (FStar.UInt.uint_t @x0) @x1 @x2))
    :pattern ((FStar.UInt.eq @x0 @x1 @x2))
    :qid equation_FStar.UInt.eq))
  :named equation_FStar.UInt.eq))
; Equation for FStar.UInt64.eq
;;; Fact-ids: Name FStar.UInt64.eq; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(234,4-234,6); use=FStar.UInt64.fsti(234,4-234,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.eq @x0 @x1)
     (FStar.UInt.eq (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.eq @x0 @x1))
    :qid equation_FStar.UInt64.eq))
  :named equation_FStar.UInt64.eq))
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
; free var typing
;;; Fact-ids: Name FStar.UInt.eq; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(165,4-165,6); use=FStar.UInt.fsti(165,4-165,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.eq @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.eq @x0 @x1 @x2))
    :qid typing_FStar.UInt.eq))
  :named typing_FStar.UInt.eq))
; free var typing
;;; Fact-ids: Name FStar.UInt64.eq; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(234,4-234,6); use=FStar.UInt64.fsti(234,4-234,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.eq @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.eq @x0 @x1))
    :qid typing_FStar.UInt64.eq))
  :named typing_FStar.UInt64.eq))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.SizeT.v x = FStar.SizeT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.UInt64.eq x.x y.x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let eq’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(84,14-84,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.SizeT.fsti(149,21-149,37); use=FStar.SizeT.fst(84,14-84,29)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(149,21-149,37); use=FStar.SizeT.fst(84,14-84,29)
               (= @x3 (Prims.op_Equality Prims.nat (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(84,14-84,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(84,14-84,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(84,14-84,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(84,14-84,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.eq
               (FStar.SizeT.__proj__Sz__item__x @x0)
               (FStar.SizeT.__proj__Sz__item__x @x1))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.SizeT.eq, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t) (z: Prims.bool).
;   (* - Could not prove post-condition *) Prims.hasEq Prims.nat
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.ne’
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
   ;; def=FStar.SizeT.fsti(152,0-154,40); use=FStar.SizeT.fsti(152,0-154,40)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t) (HasType @x2 Prims.bool))
      ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(154,34-154,35)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(152,12-152,26)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.SizeT.fsti(152,12-152,26)
        (Prims.hasEq U_zero Prims.nat))))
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

; QUERY ID: (FStar.SizeT.ne, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.ne (Term Term Term) Term)
(declare-fun FStar.UInt64.ne (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
; Equation for FStar.UInt.ne
;;; Fact-ids: Name FStar.UInt.ne; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(166,4-166,6); use=FStar.UInt.fsti(166,4-166,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.ne @x0 @x1 @x2) (Prims.op_disEquality (FStar.UInt.uint_t @x0) @x1 @x2))
    :pattern ((FStar.UInt.ne @x0 @x1 @x2))
    :qid equation_FStar.UInt.ne))
  :named equation_FStar.UInt.ne))
; Equation for FStar.UInt64.ne
;;; Fact-ids: Name FStar.UInt64.ne; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(237,4-237,6); use=FStar.UInt64.fsti(237,4-237,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.ne @x0 @x1)
     (FStar.UInt.ne (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.ne @x0 @x1))
    :qid equation_FStar.UInt64.ne))
  :named equation_FStar.UInt64.ne))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; free var typing
;;; Fact-ids: Name FStar.UInt.ne; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(166,4-166,6); use=FStar.UInt.fsti(166,4-166,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.ne @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.ne @x0 @x1 @x2))
    :qid typing_FStar.UInt.ne))
  :named typing_FStar.UInt.ne))
; free var typing
;;; Fact-ids: Name FStar.UInt64.ne; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(237,4-237,6); use=FStar.UInt64.fsti(237,4-237,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.ne @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.ne @x0 @x1))
    :qid typing_FStar.UInt64.ne))
  :named typing_FStar.UInt64.ne))
; free var typing
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
     (HasType (Prims.op_disEquality @x0 @x1 @x2) Prims.bool))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid typing_Prims.op_disEquality))
  :named typing_Prims.op_disEquality))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.SizeT.v x <> FStar.SizeT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.UInt64.ne x.x y.x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ne’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(85,14-85,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.SizeT.fsti(154,21-154,38); use=FStar.SizeT.fst(85,14-85,29)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(154,21-154,38); use=FStar.SizeT.fst(85,14-85,29)
               (= @x3 (Prims.op_disEquality Prims.nat (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(85,14-85,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(85,14-85,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(85,14-85,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(85,14-85,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.ne
               (FStar.SizeT.__proj__Sz__item__x @x0)
               (FStar.SizeT.__proj__Sz__item__x @x1))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.SizeT.ne, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.gt (Term Term Term) Term)
(declare-fun FStar.UInt64.gt (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
; Equation for FStar.UInt.gt
;;; Fact-ids: Name FStar.UInt.gt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(167,4-167,6); use=FStar.UInt.fsti(167,4-167,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.gt @x0 @x1 @x2) (Prims.op_GreaterThan @x1 @x2))
    :pattern ((FStar.UInt.gt @x0 @x1 @x2))
    :qid equation_FStar.UInt.gt))
  :named equation_FStar.UInt.gt))
; Equation for FStar.UInt64.gt
;;; Fact-ids: Name FStar.UInt64.gt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(240,4-240,6); use=FStar.UInt64.fsti(240,4-240,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.gt @x0 @x1)
     (FStar.UInt.gt (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.gt @x0 @x1))
    :qid equation_FStar.UInt64.gt))
  :named equation_FStar.UInt64.gt))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
; free var typing
;;; Fact-ids: Name FStar.UInt.gt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(167,4-167,6); use=FStar.UInt.fsti(167,4-167,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.gt @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.gt @x0 @x1 @x2))
    :qid typing_FStar.UInt.gt))
  :named typing_FStar.UInt.gt))
; free var typing
;;; Fact-ids: Name FStar.UInt64.gt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(240,4-240,6); use=FStar.UInt64.fsti(240,4-240,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.gt @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.gt @x0 @x1))
    :qid typing_FStar.UInt64.gt))
  :named typing_FStar.UInt64.gt))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.SizeT.v x > FStar.SizeT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.UInt64.gt x.x y.x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gt’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(86,14-86,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.SizeT.fsti(159,21-159,37); use=FStar.SizeT.fst(86,14-86,29)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(159,21-159,37); use=FStar.SizeT.fst(86,14-86,29)
               (= @x3 (Prims.op_GreaterThan (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(86,14-86,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(86,14-86,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(86,14-86,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(86,14-86,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.gt
               (FStar.SizeT.__proj__Sz__item__x @x0)
               (FStar.SizeT.__proj__Sz__item__x @x1))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.SizeT.gt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.gte (Term Term Term) Term)
(declare-fun FStar.UInt64.gte (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
; Equation for FStar.UInt.gte
;;; Fact-ids: Name FStar.UInt.gte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(168,4-168,7); use=FStar.UInt.fsti(168,4-168,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.gte @x0 @x1 @x2) (Prims.op_GreaterThanOrEqual @x1 @x2))
    :pattern ((FStar.UInt.gte @x0 @x1 @x2))
    :qid equation_FStar.UInt.gte))
  :named equation_FStar.UInt.gte))
; Equation for FStar.UInt64.gte
;;; Fact-ids: Name FStar.UInt64.gte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(243,4-243,7); use=FStar.UInt64.fsti(243,4-243,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.gte @x0 @x1)
     (FStar.UInt.gte (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.gte @x0 @x1))
    :qid equation_FStar.UInt64.gte))
  :named equation_FStar.UInt64.gte))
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
; free var typing
;;; Fact-ids: Name FStar.UInt.gte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(168,4-168,7); use=FStar.UInt.fsti(168,4-168,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.gte @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.gte @x0 @x1 @x2))
    :qid typing_FStar.UInt.gte))
  :named typing_FStar.UInt.gte))
; free var typing
;;; Fact-ids: Name FStar.UInt64.gte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(243,4-243,7); use=FStar.UInt64.fsti(243,4-243,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.gte @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.gte @x0 @x1))
    :qid typing_FStar.UInt64.gte))
  :named typing_FStar.UInt64.gte))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.SizeT.v x >= FStar.SizeT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.UInt64.gte x.x y.x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let gte’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(87,14-87,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.SizeT.fsti(164,21-164,38); use=FStar.SizeT.fst(87,14-87,29)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(164,21-164,38); use=FStar.SizeT.fst(87,14-87,29)
               (= @x3 (Prims.op_GreaterThanOrEqual (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(87,14-87,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(87,14-87,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(87,14-87,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(87,14-87,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.gte
               (FStar.SizeT.__proj__Sz__item__x @x0)
               (FStar.SizeT.__proj__Sz__item__x @x1))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.SizeT.gte, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.lt (Term Term Term) Term)
(declare-fun FStar.UInt64.lt (Term Term) Term)
; Equation for FStar.UInt.lt
;;; Fact-ids: Name FStar.UInt.lt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(169,4-169,6); use=FStar.UInt.fsti(169,4-169,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.lt @x0 @x1 @x2) (Prims.op_LessThan @x1 @x2))
    :pattern ((FStar.UInt.lt @x0 @x1 @x2))
    :qid equation_FStar.UInt.lt))
  :named equation_FStar.UInt.lt))
; Equation for FStar.UInt64.lt
;;; Fact-ids: Name FStar.UInt64.lt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(246,4-246,6); use=FStar.UInt64.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.lt @x0 @x1)
     (FStar.UInt.lt (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.lt @x0 @x1))
    :qid equation_FStar.UInt64.lt))
  :named equation_FStar.UInt64.lt))
; free var typing
;;; Fact-ids: Name FStar.UInt.lt; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(169,4-169,6); use=FStar.UInt.fsti(169,4-169,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lt @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.lt @x0 @x1 @x2))
    :qid typing_FStar.UInt.lt))
  :named typing_FStar.UInt.lt))
; free var typing
;;; Fact-ids: Name FStar.UInt64.lt; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(246,4-246,6); use=FStar.UInt64.fsti(246,4-246,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.lt @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.lt @x0 @x1))
    :qid typing_FStar.UInt64.lt))
  :named typing_FStar.UInt64.lt))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.SizeT.v x < FStar.SizeT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.UInt64.lt x.x y.x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lt’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(88,14-88,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.SizeT.fsti(169,21-169,37); use=FStar.SizeT.fst(88,14-88,29)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(169,21-169,37); use=FStar.SizeT.fst(88,14-88,29)
               (= @x3 (Prims.op_LessThan (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(88,14-88,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(88,14-88,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(88,14-88,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(88,14-88,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.lt
               (FStar.SizeT.__proj__Sz__item__x @x0)
               (FStar.SizeT.__proj__Sz__item__x @x1))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.SizeT.lt, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt.lte (Term Term Term) Term)
(declare-fun FStar.UInt64.lte (Term Term) Term)
; Equation for FStar.UInt.lte
;;; Fact-ids: Name FStar.UInt.lte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(170,4-170,7); use=FStar.UInt.fsti(170,4-170,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.UInt.lte @x0 @x1 @x2) (Prims.op_LessThanOrEqual @x1 @x2))
    :pattern ((FStar.UInt.lte @x0 @x1 @x2))
    :qid equation_FStar.UInt.lte))
  :named equation_FStar.UInt.lte))
; Equation for FStar.UInt64.lte
;;; Fact-ids: Name FStar.UInt64.lte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(249,4-249,7); use=FStar.UInt64.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt64.lte @x0 @x1)
     (FStar.UInt.lte (BoxInt 64) (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)))
    :pattern ((FStar.UInt64.lte @x0 @x1))
    :qid equation_FStar.UInt64.lte))
  :named equation_FStar.UInt64.lte))
; free var typing
;;; Fact-ids: Name FStar.UInt.lte; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(170,4-170,7); use=FStar.UInt.fsti(170,4-170,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lte @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.UInt.lte @x0 @x1 @x2))
    :qid typing_FStar.UInt.lte))
  :named typing_FStar.UInt.lte))
; free var typing
;;; Fact-ids: Name FStar.UInt64.lte; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(249,4-249,7); use=FStar.UInt64.fsti(249,4-249,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.lte @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt64.lte @x0 @x1))
    :qid typing_FStar.UInt64.lte))
  :named typing_FStar.UInt64.lte))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.bool).
;     (forall (pure_result: Prims.bool).
;         pure_result == (FStar.SizeT.v x <= FStar.SizeT.v y) ==> p pure_result) ==>
;     (forall (return_val: Prims.bool). return_val == FStar.UInt64.lte x.x y.x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lte’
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
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 FStar.SizeT.t))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.bool))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(89,14-89,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.bool))
              ;; def=FStar.SizeT.fsti(174,21-174,38); use=FStar.SizeT.fst(89,14-89,29)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(174,21-174,38); use=FStar.SizeT.fst(89,14-89,29)
               (= @x3 (Prims.op_LessThanOrEqual (FStar.SizeT.v @x0) (FStar.SizeT.v @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(89,14-89,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(89,14-89,29)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(89,14-89,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(89,14-89,29)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.bool)
             ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
             (=
              @x3
              (FStar.UInt64.lte
               (FStar.SizeT.__proj__Sz__item__x @x0)
               (FStar.SizeT.__proj__Sz__item__x @x1))))
            ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
            (Valid
             ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.SizeT.lte, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.unit). x >= 0 /\ FStar.SizeT.fits x ==> FStar.SizeT.fits x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __uint_to_t’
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
      (HasType @x0 Prims.int)
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(200,6-200,12)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Prims.unit)
          ;; def=FStar.SizeT.fsti(200,14-200,20); use=FStar.SizeT.fsti(200,6-200,12)
          (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=FStar.SizeT.fsti(200,24-200,30); use=FStar.SizeT.fsti(200,6-200,12)
          (Valid
           ;; def=FStar.SizeT.fsti(200,24-200,30); use=FStar.SizeT.fsti(200,6-200,12)
           (FStar.SizeT.fits @x0)))
         ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
         (or
          label_1
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
          (Valid
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(200,33-200,42)
           (FStar.SizeT.fits @x0))))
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

; QUERY ID: (FStar.SizeT.__uint_to_t, 1)
; STATUS: unsat
