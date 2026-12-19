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

(push) ;; push{1
(push) ;; push{2
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.SizeT.bound (Dummy_sort) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
(declare-fun Tm_refine_f573a4c5e7fc1ceae6d417832eb909db () Term)
(declare-fun Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801 () Term)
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
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; Typing correspondence of token to term
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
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
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(10,4-10,9); use=FStar.SizeT.fst(10,4-10,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.bound @u0) Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801)
    :pattern ((FStar.SizeT.bound @u0))
    :qid typing_FStar.SizeT.bound))
  :named typing_FStar.SizeT.bound))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named typing_Prims.nat))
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
(push) ;; push{3
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: FStar.UInt64.t{FStar.UInt64.v x < FStar.SizeT.bound}).
;   (* - Failed to prove that the type\n    ‘FStar.SizeT.t’\n    supports decidable equality because of this argument.\n  - Add either the ‘noeq’ or ‘unopteq’ qualifier *)
;   Prims.hasEq FStar.UInt64.t
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.SizeT.t’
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
   ;; def=FStar.SizeT.fst(12,0-12,59); use=FStar.SizeT.fst(12,0-12,59)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
      ;; def=FStar.SizeT.fst(12,28-12,33); use=FStar.SizeT.fst(12,28-12,33)
      (or
       label_1
       ;; def=FStar.SizeT.fst(12,28-12,33); use=FStar.SizeT.fst(12,28-12,33)
       (Valid
        ;; def=FStar.SizeT.fst(12,28-12,33); use=FStar.SizeT.fst(12,28-12,33)
        (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value)))))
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

; QUERY ID: (FStar.SizeT.t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.SizeT.bound (Dummy_sort) Term)
(declare-fun FStar.SizeT.fits (Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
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
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801 () Term)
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.bound; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_fd8ac2cdd7a38b7d07a22bdac1e00801))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.SizeT.fits x /\ (forall (pure_result: Prims.unit). x >= 0 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fits_nonneg’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fst(18,20-18,22)
          (Valid
           ;; def=FStar.SizeT.fsti(14,20-14,26); use=FStar.SizeT.fst(18,20-18,22)
           (FStar.SizeT.fits @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(18,20-18,22)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.SizeT.fsti(15,19-15,25); use=FStar.SizeT.fst(18,20-18,22)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(15,19-15,25); use=FStar.SizeT.fst(18,20-18,22)
               (>= (BoxInt_proj_0 @x0) (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(18,20-18,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(18,20-18,22)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(18,20-18,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(18,20-18,22)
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

; QUERY ID: (FStar.SizeT.fits_nonneg, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: Prims.nat).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     0 <= _ /\ _ < Prims.pow2 16 /\
;     (forall (pure_result: Prims.unit). FStar.SizeT.fits _ ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fits_at_least_16’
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
      (HasType @x0 Prims.nat)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.SizeT.fsti(23,14-23,20); use=FStar.SizeT.fst(20,25-20,27)
          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
          ;; def=FStar.SizeT.fsti(23,24-23,35); use=FStar.SizeT.fst(20,25-20,27)
          (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2 (BoxInt 16))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(20,25-20,27)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fst(20,25-20,27)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fst(20,25-20,27)
               (Valid
                ;; def=FStar.SizeT.fsti(24,13-24,19); use=FStar.SizeT.fst(20,25-20,27)
                (FStar.SizeT.fits @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(20,25-20,27)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(20,25-20,27)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(20,25-20,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(20,25-20,27)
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

; QUERY ID: (FStar.SizeT.fits_at_least_16, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.SizeT.Sz (Term) Term)
; Projector
(declare-fun FStar.SizeT.Sz_@x (Term) Term)
(declare-fun FStar.SizeT.__proj__Sz__item__x (Term) Term)
; Constructor
(declare-fun FStar.SizeT.t () Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
(declare-fun Tm_refine_f573a4c5e7fc1ceae6d417832eb909db () Term)
; Discriminator definition
(define-fun is-FStar.SizeT.Sz ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 138) (= __@x0 (FStar.SizeT.Sz (FStar.SizeT.Sz_@x __@x0)))))
; Assumption: FStar.SizeT.t__uu___haseq
;;; Fact-ids: Name FStar.SizeT.t__uu___haseq; Namespace FStar.SizeT
(assert
 (! (Valid (Prims.hasEq U_zero FStar.SizeT.t)) :named assumption_FStar.SizeT.t__uu___haseq))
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
; inversion axiom
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(12,5-12,6); use=FStar.SizeT.fst(12,5-12,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.SizeT.t) (is-FStar.SizeT.Sz @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.SizeT.t))
    :qid fuel_guarded_inversion_FStar.SizeT.t))
  :named fuel_guarded_inversion_FStar.SizeT.t))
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
;;; Fact-ids: Name FStar.SizeT.t; Namespace FStar.SizeT; Name FStar.SizeT.Sz; Namespace FStar.SizeT
(assert
 (! (HasType FStar.SizeT.t Prims.eqtype) :named kinding_FStar.SizeT.t@tok))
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
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.nat).
;     (forall (pure_result: Prims.nat). FStar.SizeT.fits pure_result ==> p pure_result) ==>
;     (FStar.UInt.size (FStar.UInt64.v x.x) 64 ==> FStar.UInt64.v x.x >= 0) /\
;     (forall (return_val: Prims.nat). return_val == FStar.UInt64.v x.x ==> p return_val)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let v’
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
      (HasType @x0 FStar.SizeT.t)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.nat))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(23,2-23,17)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.nat))
              ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fst(23,2-23,17)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fst(23,2-23,17)
               (Valid
                ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fst(23,2-23,17)
                (FStar.SizeT.fits @x2))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(23,2-23,17)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(23,2-23,17)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(23,2-23,17)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(23,2-23,17)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(23,2-23,17)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(23,2-23,17)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(23,2-23,17)
            (FStar.UInt.size (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)) (BoxInt 64)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(23,2-23,17)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(23,2-23,17)
            (>=
             (BoxInt_proj_0 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)))
             (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(23,2-23,17)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(23,2-23,17)
              (= @x2 (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0))))
             ;; def=Prims.fst(322,46-322,58); use=FStar.SizeT.fst(23,2-23,17)
             (Valid
              ;; def=Prims.fst(322,46-322,58); use=FStar.SizeT.fst(23,2-23,17)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.v, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.SizeT.v (Term) Term)
(declare-fun Tm_refine_7df43cb9feb536df62477b7b30ce1682 () Term)
; Equation for FStar.SizeT.v
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(22,4-22,5); use=FStar.SizeT.fst(22,4-22,5)
  (forall ((@x0 Term))
   (! (= (FStar.SizeT.v @x0) (FStar.UInt64.v (FStar.SizeT.__proj__Sz__item__x @x0)))
    :pattern ((FStar.SizeT.v @x0))
    :qid equation_FStar.SizeT.v))
  :named equation_FStar.SizeT.v))
; haseq for Tm_refine_7df43cb9feb536df62477b7b30ce1682
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_7df43cb9feb536df62477b7b30ce1682))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_7df43cb9feb536df62477b7b30ce1682))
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
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.v; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_7df43cb9feb536df62477b7b30ce1682 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_7df43cb9feb536df62477b7b30ce1682))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     FStar.SizeT.fits x /\
;     (forall (pure_result: FStar.SizeT.t). FStar.SizeT.v pure_result == x ==> p pure_result) ==>
;     FStar.UInt.size x 64 /\
;     (forall (any_result: Prims.int).
;         x == any_result ==>
;         (forall (pure_result: FStar.UInt64.t).
;             FStar.UInt64.v pure_result = x ==>
;             FStar.UInt64.uint_to_t x == pure_result ==>
;             FStar.UInt64.v (FStar.UInt64.uint_to_t x) < FStar.SizeT.bound /\
;             (forall (return_val: x: FStar.UInt64.t{FStar.UInt64.v x < FStar.SizeT.bound}).
;                 return_val == FStar.UInt64.uint_to_t x ==>
;                 FStar.UInt64.uint_to_t x == return_val ==>
;                 (forall (any_result: FStar.SizeT.t).
;                     any_result == FStar.SizeT.Sz (FStar.UInt64.uint_to_t x) ==>
;                     (forall (return_val: FStar.SizeT.t). return_val == any_result ==> p return_val))
;             )))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint_to_t’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(27,2-27,22)
          (Valid
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(27,2-27,22)
           (FStar.SizeT.fits @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(27,2-27,22)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(27,2-27,22)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(27,2-27,22)
               (= (FStar.SizeT.v @x2) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(27,2-27,22)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(27,2-27,22)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(27,2-27,22)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(27,2-27,22)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(27,2-27,22)
         (and
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(27,20-27,21)
          (or
           label_3
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(27,20-27,21)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fst(27,20-27,21)
            (FStar.UInt.size @x0 (BoxInt 64))))
          ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fst(27,2-27,22)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 Prims.int)
              ;; def=FStar.UInt64.fsti(57,15-57,16); use=FStar.SizeT.fst(27,2-27,22)
              (= @x0 @x2))
             ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(27,10-27,19)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 (FStar.UInt64.t Dummy_value))
                 ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.SizeT.fst(27,10-27,19)
                 (= (FStar.UInt64.v @x3) @x0)
                 ;; def=FStar.SizeT.fst(12,25-27,22); use=FStar.SizeT.fst(27,2-27,22)
                 (= (FStar.UInt64.uint_to_t @x0) @x3))
                ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fst(27,2-27,22)
                (and
                 ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(27,5-27,22)
                 (or
                  label_4
                  ;; def=FStar.SizeT.fst(12,36-12,51); use=FStar.SizeT.fst(27,5-27,22)
                  (<
                   (BoxInt_proj_0 (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)))
                   (BoxInt_proj_0
                    (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))))
                 ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fst(27,2-27,22)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Tm_refine_f573a4c5e7fc1ceae6d417832eb909db)
                     ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fst(27,2-27,22)
                     (= @x4 (FStar.UInt64.uint_to_t @x0))
                     ;; def=FStar.SizeT.fst(12,26-27,22); use=FStar.SizeT.fst(27,2-27,22)
                     (= (FStar.UInt64.uint_to_t @x0) @x4))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.SizeT.fst(27,2-27,22)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 FStar.SizeT.t)
                        ;; def=FStar.SizeT.fst(27,2-27,22); use=FStar.SizeT.fst(27,2-27,22)
                        (= @x5 (FStar.SizeT.Sz (FStar.UInt64.uint_to_t @x0))))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 FStar.SizeT.t)
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (= @x6 @x5))
                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                          (Valid
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (ApplyTT @x1 @x6)))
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

; QUERY ID: (FStar.SizeT.uint_to_t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=FStar.SizeT.fsti(44,4-46,18); use=FStar.SizeT.fsti(44,4-44,9)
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
; Encoding query formula : forall (x: FStar.SizeT.t) (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.nat).
;     FStar.SizeT.fits pure_result ==>
;     FStar.SizeT.v x == pure_result ==>
;     (forall (return_val: Prims.nat).
;         return_val == FStar.SizeT.v x ==>
;         FStar.SizeT.v x == return_val ==> FStar.SizeT.fits (FStar.SizeT.v x))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.size_v_inj’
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
   ;; def=FStar.SizeT.fsti(43,0-46,18); use=FStar.SizeT.fsti(43,0-46,18)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(45,24-45,25)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(45,24-45,25)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(45,24-45,25)
           (FStar.SizeT.fits @x2))
          ;; def=FStar.SizeT.fsti(28,20-45,28); use=FStar.SizeT.fsti(45,23-45,28)
          (= (FStar.SizeT.v @x0) @x2))
         ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(45,13-45,33)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.nat)
             ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(45,13-45,33)
             (= @x3 (FStar.SizeT.v @x0))
             ;; def=FStar.SizeT.fsti(38,15-45,28); use=FStar.SizeT.fsti(45,13-45,33)
             (= (FStar.SizeT.v @x0) @x3))
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(45,13-45,22)
            (or
             label_1
             ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(45,13-45,22)
             (Valid
              ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(45,13-45,22)
              (FStar.SizeT.fits (FStar.SizeT.v @x0)))))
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

; QUERY ID: (FStar.SizeT.size_v_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.SizeT.uint_to_t (Term) Term)
(declare-fun Tm_refine_d31dc64f66418ea46750af0abf8cb278 (Term) Term)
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
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.uint_to_t; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fsti(38,30-38,31); use=FStar.SizeT.fst(26,4-26,13)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_d31dc64f66418ea46750af0abf8cb278 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
  :named refinement_kinding_Tm_refine_d31dc64f66418ea46750af0abf8cb278))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.SizeT.uint_to_t (FStar.SizeT.v x) == x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let size_v_inj’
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
      (HasType @x0 FStar.SizeT.t)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(29,24-29,26)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.SizeT.fsti(45,13-45,33); use=FStar.SizeT.fst(29,24-29,26)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(45,13-45,33); use=FStar.SizeT.fst(29,24-29,26)
               (= (FStar.SizeT.uint_to_t (FStar.SizeT.v @x0)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(29,24-29,26)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(29,24-29,26)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(29,24-29,26)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(29,24-29,26)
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

; QUERY ID: (FStar.SizeT.size_v_inj, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.squash (Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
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
; refinement kinding
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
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
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int) (_: Prims.squash (FStar.SizeT.fits x)).
;   (* - Could not prove post-condition *) FStar.SizeT.fits x
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.size_uint_to_t_inj’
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
   ;; def=FStar.SizeT.fsti(48,0-52,26); use=FStar.SizeT.fsti(48,0-52,26)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 Prims.int) (HasType @x1 (Prims.squash (FStar.SizeT.fits @x0))))
      ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(51,16-51,25)
      (or
       label_1
       ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(51,16-51,25)
       (Valid
        ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fsti(51,16-51,25)
        (FStar.SizeT.fits @x0))))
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

; QUERY ID: (FStar.SizeT.size_uint_to_t_inj, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.SizeT.fits x /\
;     (forall (pure_result: Prims.unit).
;         FStar.SizeT.v (FStar.SizeT.uint_to_t x) == x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let size_uint_to_t_inj’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fst(30,34-30,36)
          (Valid
           ;; def=FStar.SizeT.fsti(50,14-50,20); use=FStar.SizeT.fst(30,34-30,36)
           (FStar.SizeT.fits @x0))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(30,34-30,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.SizeT.fsti(51,13-51,33); use=FStar.SizeT.fst(30,34-30,36)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(51,13-51,33); use=FStar.SizeT.fst(30,34-30,36)
               (= (FStar.SizeT.v (FStar.SizeT.uint_to_t @x0)) @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(30,34-30,36)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(30,34-30,36)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(30,34-30,36)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(30,34-30,36)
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

; QUERY ID: (FStar.SizeT.size_uint_to_t_inj, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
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
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.SizeT.fst(37,29-37,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.SizeT.fst(37,29-37,31)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(37,29-37,31)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fst(37,29-37,31)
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
; Encoding query formula : forall (any_result: Prims.nat).
;   FStar.SizeT.bound == any_result ==>
;   (FStar.SizeT.bound >= 0 ==> FStar.SizeT.bound >= 0 \/ FStar.SizeT.bound > 0) /\
;   (forall (return_val: i: Prims.int{i >= 0 \/ i > 0}).
;       return_val == FStar.SizeT.bound ==>
;       FStar.SizeT.bound == return_val ==>
;       Prims.pow2 64 > 0 ==> Prims.pow2 64 >= 0 \/ Prims.pow2 64 > 0)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let fits_u64’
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
   ;; def=Prims.fst(419,66-419,102); use=Prims.fst(458,33-458,46)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.nat)
       ;; def=Prims.fst(642,11-645,23); use=FStar.SizeT.fst(37,16-37,31)
       (= (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)) @x0))
      ;; def=Prims.fst(427,77-427,89); use=Prims.fst(427,77-427,89)
      (and
       (implies
        ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(37,16-37,28)
        (>=
         (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))
         (BoxInt_proj_0 (BoxInt 0)))
        ;; def=Prims.fst(642,18-645,23); use=FStar.SizeT.fst(37,16-37,28)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(37,16-37,28)
         (>=
          (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))
          (BoxInt_proj_0 (BoxInt 0)))
         ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fst(37,16-37,28)
         (>
          (BoxInt_proj_0 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))
          (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
           (= @x1 (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)))
           ;; def=Prims.fst(160,41-160,42); use=Prims.fst(160,41-160,42)
           (= (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value)) @x1)
           ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fst(37,32-37,39)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0))))
          ;; def=Prims.fst(642,18-645,23); use=FStar.SizeT.fst(37,32-37,39)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(37,32-37,39)
           (>= (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fst(37,32-37,39)
           (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.SizeT.fits_u64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.SizeT.fits_u32 (Dummy_sort) Term)
(declare-fun FStar.SizeT.fits_u64 (Dummy_sort) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a () Term)
; Equation for FStar.SizeT.fits_u32
;;; Fact-ids: Name FStar.SizeT.fits_u32; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(36,4-36,12); use=FStar.SizeT.fst(36,4-36,12)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.SizeT.fst(36,4-36,12); use=FStar.SizeT.fst(36,4-36,12)
     (FStar.SizeT.fits_u32 @u0)
     (Prims.eq2
      U_zero
      Prims.bool
      (Prims.op_GreaterThanOrEqual
       (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))
       (Prims.pow2 (BoxInt 32)))
      (BoxBool true)))
    :pattern
     (;; def=FStar.SizeT.fst(36,4-36,12); use=FStar.SizeT.fst(36,4-36,12)
      (FStar.SizeT.fits_u32 @u0))
    :qid equation_FStar.SizeT.fits_u32))
  :named equation_FStar.SizeT.fits_u32))
; Equation for FStar.SizeT.fits_u64
;;; Fact-ids: Name FStar.SizeT.fits_u64; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(37,4-37,12); use=FStar.SizeT.fst(37,4-37,12)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.SizeT.fst(37,4-37,12); use=FStar.SizeT.fst(37,4-37,12)
     (FStar.SizeT.fits_u64 @u0)
     (Prims.eq2
      U_zero
      Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
      (FStar.Ghost.reveal U_zero Prims.nat (FStar.SizeT.bound Dummy_value))
      (Prims.pow2 (BoxInt 64))))
    :pattern
     (;; def=FStar.SizeT.fst(37,4-37,12); use=FStar.SizeT.fst(37,4-37,12)
      (FStar.SizeT.fits_u64 @u0))
    :qid equation_FStar.SizeT.fits_u64))
  :named equation_FStar.SizeT.fits_u64))
; haseq for Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a
;;; Fact-ids: Name FStar.SizeT.fits_u64; Namespace FStar.SizeT
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.SizeT.fits_u64; Namespace FStar.SizeT
(assert
 (! ;; def=Prims.fst(642,11-645,23); use=FStar.SizeT.fst(37,29-37,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-645,23); use=FStar.SizeT.fst(37,29-37,31)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fst(37,29-37,31)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fst(37,29-37,31)
       (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
    :qid refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
  :named refinement_interpretation_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; refinement kinding
;;; Fact-ids: Name FStar.SizeT.fits_u64; Namespace FStar.SizeT
(assert
 (! (HasType Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_b197fcc3fe1a6a8a07bfa2aebd77a80a))
; free var typing
;;; Fact-ids: Name FStar.SizeT.fits_u32; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(36,4-36,12); use=FStar.SizeT.fst(36,4-36,12)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.fits_u32 @u0) Prims.prop)
    :pattern ((FStar.SizeT.fits_u32 @u0))
    :qid typing_FStar.SizeT.fits_u32))
  :named typing_FStar.SizeT.fits_u32))
; free var typing
;;; Fact-ids: Name FStar.SizeT.fits_u64; Namespace FStar.SizeT
(assert
 (! ;; def=FStar.SizeT.fst(37,4-37,12); use=FStar.SizeT.fst(37,4-37,12)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.SizeT.fits_u64 @u0) Prims.prop)
    :pattern ((FStar.SizeT.fits_u64 @u0))
    :qid typing_FStar.SizeT.fits_u64))
  :named typing_FStar.SizeT.fits_u64))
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
; Encoding query formula : forall (_: Prims.unit).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.SizeT.fits_u64 /\
;     (forall (pure_result: Prims.unit). FStar.SizeT.fits_u32 ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fits_u64_implies_fits_32’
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
      (HasType @x0 Prims.unit)
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.SizeT.fst(41,14-41,22); use=FStar.SizeT.fst(43,4-43,6)
          (Valid
           ;; def=FStar.SizeT.fst(41,14-41,22); use=FStar.SizeT.fst(43,4-43,6)
           (FStar.SizeT.fits_u64 Dummy_value))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(43,4-43,6)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.SizeT.fst(42,13-42,21); use=FStar.SizeT.fst(43,4-43,6)
              (or
               label_2
               ;; def=FStar.SizeT.fst(42,13-42,21); use=FStar.SizeT.fst(43,4-43,6)
               (Valid
                ;; def=FStar.SizeT.fst(42,13-42,21); use=FStar.SizeT.fst(43,4-43,6)
                (FStar.SizeT.fits_u32 Dummy_value))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(43,4-43,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(43,4-43,6)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(43,4-43,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(43,4-43,6)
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

; QUERY ID: (FStar.SizeT.fits_u64_implies_fits_32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.SizeT.fits_u32 /\ 0 <= x /\ x < Prims.pow2 32 /\
;     (forall (pure_result: Prims.unit). FStar.SizeT.fits x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fits_u32_implies_fits’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.SizeT.fst(47,14-47,22); use=FStar.SizeT.fst(49,4-49,6)
          (Valid
           ;; def=FStar.SizeT.fst(47,14-47,22); use=FStar.SizeT.fst(49,4-49,6)
           (FStar.SizeT.fits_u32 Dummy_value))
          ;; def=FStar.SizeT.fst(47,26-47,32); use=FStar.SizeT.fst(49,4-49,6)
          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
          ;; def=FStar.SizeT.fst(47,36-47,47); use=FStar.SizeT.fst(49,4-49,6)
          (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(49,4-49,6)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.SizeT.fst(48,13-48,19); use=FStar.SizeT.fst(49,4-49,6)
              (or
               label_2
               ;; def=FStar.SizeT.fst(48,13-48,19); use=FStar.SizeT.fst(49,4-49,6)
               (Valid
                ;; def=FStar.SizeT.fst(48,13-48,19); use=FStar.SizeT.fst(49,4-49,6)
                (FStar.SizeT.fits @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(49,4-49,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(49,4-49,6)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(49,4-49,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(49,4-49,6)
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

; QUERY ID: (FStar.SizeT.fits_u32_implies_fits, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: Prims.int).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.SizeT.fits_u64 /\ 0 <= x /\ x < Prims.pow2 64 /\
;     (forall (pure_result: Prims.unit). FStar.SizeT.fits x ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fits_u64_implies_fits’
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
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.SizeT.fst(53,14-53,22); use=FStar.SizeT.fst(55,4-55,6)
          (Valid
           ;; def=FStar.SizeT.fst(53,14-53,22); use=FStar.SizeT.fst(55,4-55,6)
           (FStar.SizeT.fits_u64 Dummy_value))
          ;; def=FStar.SizeT.fst(53,26-53,32); use=FStar.SizeT.fst(55,4-55,6)
          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x0))
          ;; def=FStar.SizeT.fst(53,36-53,47); use=FStar.SizeT.fst(55,4-55,6)
          (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 (Prims.pow2 (BoxInt 64))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(55,4-55,6)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 Prims.unit))
              ;; def=FStar.SizeT.fst(54,13-54,19); use=FStar.SizeT.fst(55,4-55,6)
              (or
               label_2
               ;; def=FStar.SizeT.fst(54,13-54,19); use=FStar.SizeT.fst(55,4-55,6)
               (Valid
                ;; def=FStar.SizeT.fst(54,13-54,19); use=FStar.SizeT.fst(55,4-55,6)
                (FStar.SizeT.fits @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(55,4-55,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(55,4-55,6)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(55,4-55,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(55,4-55,6)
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

; QUERY ID: (FStar.SizeT.fits_u64_implies_fits, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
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
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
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
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ba463fe565d79986922676c714334067 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(76,15-76,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ba463fe565d79986922676c714334067 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ba463fe565d79986922676c714334067 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ba463fe565d79986922676c714334067))
  :named refinement_kinding_Tm_refine_ba463fe565d79986922676c714334067))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(76,15-76,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ba463fe565d79986922676c714334067 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(77,12-77,38); use=FStar.SizeT.fsti(76,24-76,28)
      (or
       ;; def=FStar.SizeT.fsti(77,12-77,20); use=FStar.SizeT.fsti(76,24-76,28)
       (Valid
        ;; def=FStar.SizeT.fsti(77,12-77,20); use=FStar.SizeT.fsti(76,24-76,28)
        (FStar.SizeT.fits_u32 Dummy_value))
       ;; def=FStar.SizeT.fsti(77,24-77,38); use=FStar.SizeT.fsti(76,24-76,28)
       (Valid
        ;; def=FStar.SizeT.fsti(77,24-77,38); use=FStar.SizeT.fsti(76,24-76,28)
        (FStar.SizeT.fits (FStar.UInt32.v @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ba463fe565d79986922676c714334067 @x2)))
    :qid refinement_interpretation_Tm_refine_ba463fe565d79986922676c714334067))
  :named refinement_interpretation_Tm_refine_ba463fe565d79986922676c714334067))
; haseq for Tm_refine_ba463fe565d79986922676c714334067
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(76,15-76,30)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ba463fe565d79986922676c714334067 @x0)))
     (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ba463fe565d79986922676c714334067 @x0))))
    :qid haseqTm_refine_ba463fe565d79986922676c714334067))
  :named haseqTm_refine_ba463fe565d79986922676c714334067))
(declare-fun Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(76,15-76,30)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
    :qid refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
  :named refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; haseq for Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; Encoding query formula : forall (x: FStar.UInt32.t)
;   (y: _: FStar.SizeT.t{FStar.SizeT.fits_u32 \/ FStar.SizeT.fits (FStar.UInt32.v x)}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.nat).
;     FStar.SizeT.fits pure_result ==>
;     FStar.SizeT.v y == pure_result ==>
;     (FStar.SizeT.v y >= 0 ==> FStar.SizeT.v y >= 0 \/ FStar.UInt.size (FStar.SizeT.v y) 32) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 32}).
;         return_val == FStar.SizeT.v y ==>
;         FStar.SizeT.v y == return_val ==>
;         FStar.UInt.size (FStar.UInt32.v x) 32 ==>
;         FStar.UInt32.v x >= 0 \/ FStar.UInt.size (FStar.UInt32.v x) 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.of_u32’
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
   ;; def=FStar.SizeT.fsti(76,0-78,37); use=FStar.SizeT.fsti(76,0-78,37)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       (HasType @x1 (Tm_refine_ba463fe565d79986922676c714334067 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(76,15-76,30)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(76,15-76,30)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(76,15-76,30)
           (FStar.SizeT.fits @x2))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
          (= (FStar.SizeT.v @x1) @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(76,15-76,30)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(76,15-76,30)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(78,21-78,24)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(76,15-76,30)
            (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
             (FStar.UInt.size (FStar.SizeT.v @x1) (BoxInt 32)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(76,15-76,30)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(76,15-76,30)
              (= @x3 (FStar.SizeT.v @x1))
              ;; def=Prims.fst(160,41-160,42); use=FStar.SizeT.fsti(76,15-76,30)
              (= (FStar.SizeT.v @x1) @x3)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(78,28-78,35)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(76,15-76,30)
              (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(76,15-76,30)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.SizeT.of_u32, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (FStar.SizeT.fits_u32 \/ FStar.SizeT.fits (FStar.UInt32.v x)) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt32.v x ==> p pure_result) ==>
;     FStar.SizeT.fits (FStar.UInt32.v x) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt32.v x ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let of_u32’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=FStar.SizeT.fsti(77,12-77,38); use=FStar.SizeT.fst(58,4-58,23)
          (or
           ;; def=FStar.SizeT.fsti(77,12-77,20); use=FStar.SizeT.fst(58,4-58,23)
           (Valid
            ;; def=FStar.SizeT.fsti(77,12-77,20); use=FStar.SizeT.fst(58,4-58,23)
            (FStar.SizeT.fits_u32 Dummy_value))
           ;; def=FStar.SizeT.fsti(77,24-77,38); use=FStar.SizeT.fst(58,4-58,23)
           (Valid
            ;; def=FStar.SizeT.fsti(77,24-77,38); use=FStar.SizeT.fst(58,4-58,23)
            (FStar.SizeT.fits (FStar.UInt32.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(58,4-58,23)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(78,21-78,35); use=FStar.SizeT.fst(58,4-58,23)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(78,21-78,35); use=FStar.SizeT.fst(58,4-58,23)
               (= (FStar.SizeT.v @x2) (FStar.UInt32.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(58,4-58,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(58,4-58,23)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(58,4-58,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(58,4-58,23)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fst(58,4-58,23)
         (and
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(58,4-58,13)
          (or
           label_3
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(58,4-58,13)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(58,4-58,13)
            (FStar.SizeT.fits (FStar.UInt32.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(58,4-58,23)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 FStar.SizeT.t)
              ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(58,4-58,13)
              (= (FStar.SizeT.v @x2) (FStar.UInt32.v @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(58,4-58,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(58,4-58,23)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.of_u32, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(84,15-84,30)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
  :named refinement_kinding_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(84,15-84,30)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(85,12-85,38); use=FStar.SizeT.fsti(84,24-84,28)
      (or
       ;; def=FStar.SizeT.fsti(85,12-85,20); use=FStar.SizeT.fsti(84,24-84,28)
       (Valid
        ;; def=FStar.SizeT.fsti(85,12-85,20); use=FStar.SizeT.fsti(84,24-84,28)
        (FStar.SizeT.fits_u64 Dummy_value))
       ;; def=FStar.SizeT.fsti(85,24-85,38); use=FStar.SizeT.fsti(84,24-84,28)
       (Valid
        ;; def=FStar.SizeT.fsti(85,24-85,38); use=FStar.SizeT.fsti(84,24-84,28)
        (FStar.SizeT.fits (FStar.UInt64.v @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x2)))
    :qid refinement_interpretation_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
  :named refinement_interpretation_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
; haseq for Tm_refine_fa06c95e71b9ada148e4a812dc2fe406
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(84,15-84,30)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0)))
     (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0))))
    :qid haseqTm_refine_fa06c95e71b9ada148e4a812dc2fe406))
  :named haseqTm_refine_fa06c95e71b9ada148e4a812dc2fe406))
(declare-fun Tm_refine_ee1183c451e634140b5af9a170692603 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ee1183c451e634140b5af9a170692603 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ee1183c451e634140b5af9a170692603))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ee1183c451e634140b5af9a170692603)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(84,15-84,30)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
        (FStar.UInt.size @x1 (BoxInt 64))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ee1183c451e634140b5af9a170692603))
    :qid refinement_interpretation_Tm_refine_ee1183c451e634140b5af9a170692603))
  :named refinement_interpretation_Tm_refine_ee1183c451e634140b5af9a170692603))
; haseq for Tm_refine_ee1183c451e634140b5af9a170692603
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ee1183c451e634140b5af9a170692603))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_ee1183c451e634140b5af9a170692603))
; Encoding query formula : forall (x: FStar.UInt64.t)
;   (y: _: FStar.SizeT.t{FStar.SizeT.fits_u64 \/ FStar.SizeT.fits (FStar.UInt64.v x)}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.nat).
;     FStar.SizeT.fits pure_result ==>
;     FStar.SizeT.v y == pure_result ==>
;     (FStar.SizeT.v y >= 0 ==> FStar.SizeT.v y >= 0 \/ FStar.UInt.size (FStar.SizeT.v y) 64) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 64}).
;         return_val == FStar.SizeT.v y ==>
;         FStar.SizeT.v y == return_val ==>
;         FStar.UInt.size (FStar.UInt64.v x) 64 ==>
;         FStar.UInt64.v x >= 0 \/ FStar.UInt.size (FStar.UInt64.v x) 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.of_u64’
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
   ;; def=FStar.SizeT.fsti(84,0-86,37); use=FStar.SizeT.fsti(84,0-86,37)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt64.t Dummy_value))
       (HasType @x1 (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(84,15-84,30)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(84,15-84,30)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(84,15-84,30)
           (FStar.SizeT.fits @x2))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
          (= (FStar.SizeT.v @x1) @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(84,15-84,30)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(84,15-84,30)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(86,21-86,24)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(84,15-84,30)
            (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
             (FStar.UInt.size (FStar.SizeT.v @x1) (BoxInt 64)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(84,15-84,30)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_ee1183c451e634140b5af9a170692603)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(84,15-84,30)
              (= @x3 (FStar.SizeT.v @x1))
              ;; def=Prims.fst(160,41-160,42); use=FStar.SizeT.fsti(84,15-84,30)
              (= (FStar.SizeT.v @x1) @x3)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
               (FStar.UInt.size (FStar.UInt64.v @x0) (BoxInt 64))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(86,28-86,35)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(84,15-84,30)
              (>= (BoxInt_proj_0 (FStar.UInt64.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(84,15-84,30)
               (FStar.UInt.size (FStar.UInt64.v @x0) (BoxInt 64)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.SizeT.of_u64, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (FStar.SizeT.fits_u64 \/ FStar.SizeT.fits (FStar.UInt64.v x)) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt64.v x ==> p pure_result) ==>
;     FStar.SizeT.fits (FStar.UInt64.v x) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt64.v x ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let of_u64’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=FStar.SizeT.fsti(85,12-85,38); use=FStar.SizeT.fst(61,4-61,23)
          (or
           ;; def=FStar.SizeT.fsti(85,12-85,20); use=FStar.SizeT.fst(61,4-61,23)
           (Valid
            ;; def=FStar.SizeT.fsti(85,12-85,20); use=FStar.SizeT.fst(61,4-61,23)
            (FStar.SizeT.fits_u64 Dummy_value))
           ;; def=FStar.SizeT.fsti(85,24-85,38); use=FStar.SizeT.fst(61,4-61,23)
           (Valid
            ;; def=FStar.SizeT.fsti(85,24-85,38); use=FStar.SizeT.fst(61,4-61,23)
            (FStar.SizeT.fits (FStar.UInt64.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(61,4-61,23)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(86,21-86,35); use=FStar.SizeT.fst(61,4-61,23)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(86,21-86,35); use=FStar.SizeT.fst(61,4-61,23)
               (= (FStar.SizeT.v @x2) (FStar.UInt64.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(61,4-61,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(61,4-61,23)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(61,4-61,23)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(61,4-61,23)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fst(61,4-61,23)
         (and
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(61,4-61,13)
          (or
           label_3
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(61,4-61,13)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(61,4-61,13)
            (FStar.SizeT.fits (FStar.UInt64.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(61,4-61,23)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 FStar.SizeT.t)
              ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(61,4-61,13)
              (= (FStar.SizeT.v @x2) (FStar.UInt64.v @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(61,4-61,23)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(61,4-61,23)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.of_u64, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.UInt16.t (Dummy_sort) Term)
(declare-fun FStar.UInt16.uint_to_t (Term) Term)
(declare-fun FStar.UInt16.v (Term) Term)
(declare-fun Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 (Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.UInt16.t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(47,8-47,9); use=FStar.UInt16.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt16.t @u0)))
    :pattern ((FStar.UInt16.t @u0))
    :qid constructor_distinct_FStar.UInt16.t))
  :named constructor_distinct_FStar.UInt16.t))
; haseq for Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0))))
    :qid haseqTm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named haseqTm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; Lemma: FStar.UInt16.uv_inv
;;; Fact-ids: Name FStar.UInt16.uv_inv; Namespace FStar.UInt16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt16.t Dummy_value))
     ;; def=FStar.UInt16.fsti(63,11-63,33); use=FStar.UInt16.fsti(63,11-63,33)
     (= (FStar.UInt16.uint_to_t (FStar.UInt16.v @x0)) @x0))
    :pattern ((FStar.UInt16.v @x0))
    :qid lemma_FStar.UInt16.uv_inv))
  :named lemma_FStar.UInt16.uv_inv))
; Lemma: FStar.UInt16.vu_inv
;;; Fact-ids: Name FStar.UInt16.vu_inv; Namespace FStar.UInt16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 16)))
     ;; def=FStar.UInt16.fsti(68,11-68,33); use=FStar.UInt16.fsti(68,11-68,33)
     (= (FStar.UInt16.v (FStar.UInt16.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt16.uint_to_t @x0))
    :qid lemma_FStar.UInt16.vu_inv))
  :named lemma_FStar.UInt16.vu_inv))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.UInt16.fsti(59,21-59,28)
      (= (FStar.UInt16.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x2)))
    :qid refinement_interpretation_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named refinement_interpretation_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; refinement kinding
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named refinement_kinding_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; free var typing
;;; Fact-ids: Name FStar.UInt16.t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(47,8-47,9); use=FStar.UInt16.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt16.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt16.t @u0))
    :qid typing_FStar.UInt16.t))
  :named typing_FStar.UInt16.t))
; free var typing
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,4-57,13); use=FStar.UInt16.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 16)))
     (HasType (FStar.UInt16.uint_to_t @x0) (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0)))
    :pattern ((FStar.UInt16.uint_to_t @x0))
    :qid typing_FStar.UInt16.uint_to_t))
  :named typing_FStar.UInt16.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt16.v; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(51,4-51,5); use=FStar.UInt16.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt16.t Dummy_value))
     (HasType (FStar.UInt16.v @x0) (FStar.UInt.uint_t (BoxInt 16))))
    :pattern ((FStar.UInt16.v @x0))
    :qid typing_FStar.UInt16.v))
  :named typing_FStar.UInt16.v))
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_bce498c6dfb8cec3e076c26c29ac379d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_bce498c6dfb8cec3e076c26c29ac379d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_bce498c6dfb8cec3e076c26c29ac379d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_bce498c6dfb8cec3e076c26c29ac379d)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(88,23-88,38)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
        (FStar.UInt.size @x1 (BoxInt 16))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_bce498c6dfb8cec3e076c26c29ac379d))
    :qid refinement_interpretation_Tm_refine_bce498c6dfb8cec3e076c26c29ac379d))
  :named refinement_interpretation_Tm_refine_bce498c6dfb8cec3e076c26c29ac379d))
; haseq for Tm_refine_bce498c6dfb8cec3e076c26c29ac379d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_bce498c6dfb8cec3e076c26c29ac379d))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_bce498c6dfb8cec3e076c26c29ac379d))
; Encoding query formula : forall (x: FStar.UInt16.t) (y: FStar.SizeT.t).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.nat).
;     FStar.SizeT.fits pure_result ==>
;     FStar.SizeT.v y == pure_result ==>
;     (FStar.SizeT.v y >= 0 ==> FStar.SizeT.v y >= 0 \/ FStar.UInt.size (FStar.SizeT.v y) 16) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 16}).
;         return_val == FStar.SizeT.v y ==>
;         FStar.SizeT.v y == return_val ==>
;         FStar.UInt.size (FStar.UInt16.v x) 16 ==>
;         FStar.UInt16.v x >= 0 \/ FStar.UInt.size (FStar.UInt16.v x) 16)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.uint16_to_sizet’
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
   ;; def=FStar.SizeT.fsti(88,0-90,35); use=FStar.SizeT.fsti(88,0-90,35)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (FStar.UInt16.t Dummy_value)) (HasType @x1 FStar.SizeT.t))
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(88,23-88,38)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(88,23-88,38)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(88,23-88,38)
           (FStar.SizeT.fits @x2))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
          (= (FStar.SizeT.v @x1) @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(88,23-88,38)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(88,23-88,38)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(90,20-90,23)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(88,23-88,38)
            (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
             (FStar.UInt.size (FStar.SizeT.v @x1) (BoxInt 16)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(88,23-88,38)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_bce498c6dfb8cec3e076c26c29ac379d)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(88,23-88,38)
              (= @x3 (FStar.SizeT.v @x1))
              ;; def=Prims.fst(160,41-160,42); use=FStar.SizeT.fsti(88,23-88,38)
              (= (FStar.SizeT.v @x1) @x3)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(90,27-90,34)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(88,23-88,38)
              (>= (BoxInt_proj_0 (FStar.UInt16.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(88,23-88,38)
               (FStar.UInt.size (FStar.UInt16.v @x0) (BoxInt 16)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.SizeT.uint16_to_sizet, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt16.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt16.v x ==> p pure_result) ==>
;     FStar.SizeT.fits (FStar.UInt16.v x) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt16.v x ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint16_to_sizet’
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
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(63,24-63,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(90,20-90,34); use=FStar.SizeT.fst(63,24-63,43)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(90,20-90,34); use=FStar.SizeT.fst(63,24-63,43)
               (= (FStar.SizeT.v @x2) (FStar.UInt16.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(63,24-63,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(63,24-63,43)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(63,24-63,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(63,24-63,43)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fst(63,24-63,43)
         (and
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(63,24-63,33)
          (or
           label_3
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(63,24-63,33)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(63,24-63,33)
            (FStar.SizeT.fits (FStar.UInt16.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(63,24-63,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 FStar.SizeT.t)
              ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(63,24-63,33)
              (= (FStar.SizeT.v @x2) (FStar.UInt16.v @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(63,24-63,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(63,24-63,43)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.uint16_to_sizet, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ba463fe565d79986922676c714334067 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(92,23-92,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ba463fe565d79986922676c714334067 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ba463fe565d79986922676c714334067 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ba463fe565d79986922676c714334067))
  :named refinement_kinding_Tm_refine_ba463fe565d79986922676c714334067))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(92,23-92,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ba463fe565d79986922676c714334067 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(93,12-93,38); use=FStar.SizeT.fsti(92,32-92,36)
      (or
       ;; def=FStar.SizeT.fsti(93,12-93,20); use=FStar.SizeT.fsti(92,32-92,36)
       (Valid
        ;; def=FStar.SizeT.fsti(93,12-93,20); use=FStar.SizeT.fsti(92,32-92,36)
        (FStar.SizeT.fits_u32 Dummy_value))
       ;; def=FStar.SizeT.fsti(93,24-93,38); use=FStar.SizeT.fsti(92,32-92,36)
       (Valid
        ;; def=FStar.SizeT.fsti(93,24-93,38); use=FStar.SizeT.fsti(92,32-92,36)
        (FStar.SizeT.fits (FStar.UInt32.v @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ba463fe565d79986922676c714334067 @x2)))
    :qid refinement_interpretation_Tm_refine_ba463fe565d79986922676c714334067))
  :named refinement_interpretation_Tm_refine_ba463fe565d79986922676c714334067))
; haseq for Tm_refine_ba463fe565d79986922676c714334067
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(92,23-92,38)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ba463fe565d79986922676c714334067 @x0)))
     (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ba463fe565d79986922676c714334067 @x0))))
    :qid haseqTm_refine_ba463fe565d79986922676c714334067))
  :named haseqTm_refine_ba463fe565d79986922676c714334067))
(declare-fun Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(92,23-92,38)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
        (FStar.UInt.size @x1 (BoxInt 32))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
    :qid refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
  :named refinement_interpretation_Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; haseq for Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_4e2d0d5299cb7b3179b6095d11ce897e))
; Encoding query formula : forall (x: FStar.UInt32.t)
;   (y: _: FStar.SizeT.t{FStar.SizeT.fits_u32 \/ FStar.SizeT.fits (FStar.UInt32.v x)}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.nat).
;     FStar.SizeT.fits pure_result ==>
;     FStar.SizeT.v y == pure_result ==>
;     (FStar.SizeT.v y >= 0 ==> FStar.SizeT.v y >= 0 \/ FStar.UInt.size (FStar.SizeT.v y) 32) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 32}).
;         return_val == FStar.SizeT.v y ==>
;         FStar.SizeT.v y == return_val ==>
;         FStar.UInt.size (FStar.UInt32.v x) 32 ==>
;         FStar.UInt32.v x >= 0 \/ FStar.UInt.size (FStar.UInt32.v x) 32)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.uint32_to_sizet’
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
   ;; def=FStar.SizeT.fsti(92,0-94,35); use=FStar.SizeT.fsti(92,0-94,35)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt32.t Dummy_value))
       (HasType @x1 (Tm_refine_ba463fe565d79986922676c714334067 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(92,23-92,38)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(92,23-92,38)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(92,23-92,38)
           (FStar.SizeT.fits @x2))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
          (= (FStar.SizeT.v @x1) @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(92,23-92,38)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(92,23-92,38)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(94,20-94,23)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(92,23-92,38)
            (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
             (FStar.UInt.size (FStar.SizeT.v @x1) (BoxInt 32)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(92,23-92,38)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_4e2d0d5299cb7b3179b6095d11ce897e)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(92,23-92,38)
              (= @x3 (FStar.SizeT.v @x1))
              ;; def=Prims.fst(160,41-160,42); use=FStar.SizeT.fsti(92,23-92,38)
              (= (FStar.SizeT.v @x1) @x3)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(94,27-94,34)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(92,23-92,38)
              (>= (BoxInt_proj_0 (FStar.UInt32.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(92,23-92,38)
               (FStar.UInt.size (FStar.UInt32.v @x0) (BoxInt 32)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.SizeT.uint32_to_sizet, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (FStar.SizeT.fits_u32 \/ FStar.SizeT.fits (FStar.UInt32.v x)) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt32.v x ==> p pure_result) ==>
;     FStar.SizeT.fits (FStar.UInt32.v x) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt32.v x ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint32_to_sizet’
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
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=FStar.SizeT.fsti(93,12-93,38); use=FStar.SizeT.fst(64,24-64,43)
          (or
           ;; def=FStar.SizeT.fsti(93,12-93,20); use=FStar.SizeT.fst(64,24-64,43)
           (Valid
            ;; def=FStar.SizeT.fsti(93,12-93,20); use=FStar.SizeT.fst(64,24-64,43)
            (FStar.SizeT.fits_u32 Dummy_value))
           ;; def=FStar.SizeT.fsti(93,24-93,38); use=FStar.SizeT.fst(64,24-64,43)
           (Valid
            ;; def=FStar.SizeT.fsti(93,24-93,38); use=FStar.SizeT.fst(64,24-64,43)
            (FStar.SizeT.fits (FStar.UInt32.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(64,24-64,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(94,20-94,34); use=FStar.SizeT.fst(64,24-64,43)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(94,20-94,34); use=FStar.SizeT.fst(64,24-64,43)
               (= (FStar.SizeT.v @x2) (FStar.UInt32.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(64,24-64,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(64,24-64,43)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(64,24-64,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(64,24-64,43)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fst(64,24-64,43)
         (and
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(64,24-64,33)
          (or
           label_3
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(64,24-64,33)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(64,24-64,33)
            (FStar.SizeT.fits (FStar.UInt32.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(64,24-64,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 FStar.SizeT.t)
              ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(64,24-64,33)
              (= (FStar.SizeT.v @x2) (FStar.UInt32.v @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(64,24-64,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(64,24-64,43)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.uint32_to_sizet, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(96,23-96,38)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
  :named refinement_kinding_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(96,23-96,38)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.SizeT.t)
      ;; def=FStar.SizeT.fsti(97,12-97,38); use=FStar.SizeT.fsti(96,32-96,36)
      (or
       ;; def=FStar.SizeT.fsti(97,12-97,20); use=FStar.SizeT.fsti(96,32-96,36)
       (Valid
        ;; def=FStar.SizeT.fsti(97,12-97,20); use=FStar.SizeT.fsti(96,32-96,36)
        (FStar.SizeT.fits_u64 Dummy_value))
       ;; def=FStar.SizeT.fsti(97,24-97,38); use=FStar.SizeT.fsti(96,32-96,36)
       (Valid
        ;; def=FStar.SizeT.fsti(97,24-97,38); use=FStar.SizeT.fsti(96,32-96,36)
        (FStar.SizeT.fits (FStar.UInt64.v @x2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x2)))
    :qid refinement_interpretation_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
  :named refinement_interpretation_Tm_refine_fa06c95e71b9ada148e4a812dc2fe406))
; haseq for Tm_refine_fa06c95e71b9ada148e4a812dc2fe406
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.SizeT.fsti(96,23-96,38)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0)))
     (Valid (Prims.hasEq U_zero FStar.SizeT.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0))))
    :qid haseqTm_refine_fa06c95e71b9ada148e4a812dc2fe406))
  :named haseqTm_refine_fa06c95e71b9ada148e4a812dc2fe406))
(declare-fun Tm_refine_ee1183c451e634140b5af9a170692603 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ee1183c451e634140b5af9a170692603 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ee1183c451e634140b5af9a170692603))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ee1183c451e634140b5af9a170692603)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
      (or
       ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(96,23-96,38)
       (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
       (Valid
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
        (FStar.UInt.size @x1 (BoxInt 64))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ee1183c451e634140b5af9a170692603))
    :qid refinement_interpretation_Tm_refine_ee1183c451e634140b5af9a170692603))
  :named refinement_interpretation_Tm_refine_ee1183c451e634140b5af9a170692603))
; haseq for Tm_refine_ee1183c451e634140b5af9a170692603
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ee1183c451e634140b5af9a170692603))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_ee1183c451e634140b5af9a170692603))
; Encoding query formula : forall (x: FStar.UInt64.t)
;   (y: _: FStar.SizeT.t{FStar.SizeT.fits_u64 \/ FStar.SizeT.fits (FStar.UInt64.v x)}).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.nat).
;     FStar.SizeT.fits pure_result ==>
;     FStar.SizeT.v y == pure_result ==>
;     (FStar.SizeT.v y >= 0 ==> FStar.SizeT.v y >= 0 \/ FStar.UInt.size (FStar.SizeT.v y) 64) /\
;     (forall (return_val: i: Prims.int{i >= 0 \/ FStar.UInt.size i 64}).
;         return_val == FStar.SizeT.v y ==>
;         FStar.SizeT.v y == return_val ==>
;         FStar.UInt.size (FStar.UInt64.v x) 64 ==>
;         FStar.UInt64.v x >= 0 \/ FStar.UInt.size (FStar.UInt64.v x) 64)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.uint64_to_sizet’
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
   ;; def=FStar.SizeT.fsti(96,0-98,35); use=FStar.SizeT.fsti(96,0-98,35)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.UInt64.t Dummy_value))
       (HasType @x1 (Tm_refine_fa06c95e71b9ada148e4a812dc2fe406 @x0)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(96,23-96,38)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(96,23-96,38)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(96,23-96,38)
           (FStar.SizeT.fits @x2))
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
          (= (FStar.SizeT.v @x1) @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.SizeT.fsti(96,23-96,38)
         (and
          (implies
           ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(96,23-96,38)
           (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(98,20-98,23)
           (or
            label_1
            ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(96,23-96,38)
            (>= (BoxInt_proj_0 (FStar.SizeT.v @x1)) (BoxInt_proj_0 (BoxInt 0)))
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
            (Valid
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
             (FStar.UInt.size (FStar.SizeT.v @x1) (BoxInt 64)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(96,23-96,38)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_ee1183c451e634140b5af9a170692603)
              ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(96,23-96,38)
              (= @x3 (FStar.SizeT.v @x1))
              ;; def=Prims.fst(160,41-160,42); use=FStar.SizeT.fsti(96,23-96,38)
              (= (FStar.SizeT.v @x1) @x3)
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
               (FStar.UInt.size (FStar.UInt64.v @x0) (BoxInt 64))))
             ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(98,27-98,34)
             (or
              label_2
              ;; def=Prims.fst(642,18-642,24); use=FStar.SizeT.fsti(96,23-96,38)
              (>= (BoxInt_proj_0 (FStar.UInt64.v @x0)) (BoxInt_proj_0 (BoxInt 0)))
              ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
              (Valid
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.SizeT.fsti(96,23-96,38)
               (FStar.UInt.size (FStar.UInt64.v @x0) (BoxInt 64)))))
            :qid @query.2))))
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

; QUERY ID: (FStar.SizeT.uint64_to_sizet, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.UInt64.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.SizeT.t).
;     (FStar.SizeT.fits_u64 \/ FStar.SizeT.fits (FStar.UInt64.v x)) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt64.v x ==> p pure_result) ==>
;     FStar.SizeT.fits (FStar.UInt64.v x) /\
;     (forall (pure_result: FStar.SizeT.t).
;         FStar.SizeT.v pure_result == FStar.UInt64.v x ==> p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let uint64_to_sizet’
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
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.SizeT.t))
          ;; def=FStar.SizeT.fsti(97,12-97,38); use=FStar.SizeT.fst(65,24-65,43)
          (or
           ;; def=FStar.SizeT.fsti(97,12-97,20); use=FStar.SizeT.fst(65,24-65,43)
           (Valid
            ;; def=FStar.SizeT.fsti(97,12-97,20); use=FStar.SizeT.fst(65,24-65,43)
            (FStar.SizeT.fits_u64 Dummy_value))
           ;; def=FStar.SizeT.fsti(97,24-97,38); use=FStar.SizeT.fst(65,24-65,43)
           (Valid
            ;; def=FStar.SizeT.fsti(97,24-97,38); use=FStar.SizeT.fst(65,24-65,43)
            (FStar.SizeT.fits (FStar.UInt64.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(65,24-65,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (or label_1 (HasType @x2 FStar.SizeT.t))
              ;; def=FStar.SizeT.fsti(98,20-98,34); use=FStar.SizeT.fst(65,24-65,43)
              (or
               label_2
               ;; def=FStar.SizeT.fsti(98,20-98,34); use=FStar.SizeT.fst(65,24-65,43)
               (= (FStar.SizeT.v @x2) (FStar.UInt64.v @x0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(65,24-65,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(65,24-65,43)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(65,24-65,43)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(65,24-65,43)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=FStar.SizeT.fst(65,24-65,43)
         (and
          ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(65,24-65,33)
          (or
           label_3
           ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(65,24-65,33)
           (Valid
            ;; def=FStar.SizeT.fsti(39,12-39,20); use=FStar.SizeT.fst(65,24-65,33)
            (FStar.SizeT.fits (FStar.UInt64.v @x0))))
          ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fst(65,24-65,43)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 FStar.SizeT.t)
              ;; def=FStar.SizeT.fsti(40,21-40,29); use=FStar.SizeT.fst(65,24-65,33)
              (= (FStar.SizeT.v @x2) (FStar.UInt64.v @x0)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(65,24-65,43)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.SizeT.fst(65,24-65,43)
              (ApplyTT @x1 @x2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.SizeT.uint64_to_sizet, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x: FStar.SizeT.t) (y: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (pure_result: Prims.nat).
;     FStar.SizeT.fits pure_result ==>
;     FStar.SizeT.v x == pure_result ==>
;     (forall (return_val: Prims.nat).
;         return_val == FStar.SizeT.v x ==>
;         FStar.SizeT.v x == return_val ==> Prims.pow2 32 > 0 ==> Prims.pow2 32 <> 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.SizeT.sizet_to_uint32’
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
   ;; def=FStar.SizeT.fsti(100,0-102,45); use=FStar.SizeT.fsti(100,0-102,45)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.SizeT.t) (HasType @x1 (FStar.UInt32.t Dummy_value)))
      ;; def=Prims.fst(409,36-409,97); use=FStar.SizeT.fsti(100,23-100,38)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 Prims.nat)
          ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(100,23-100,38)
          (Valid
           ;; def=FStar.SizeT.fsti(30,21-30,27); use=FStar.SizeT.fsti(100,23-100,38)
           (FStar.SizeT.fits @x2))
          ;; def=FStar.SizeT.fsti(28,20-102,34); use=FStar.SizeT.fsti(100,23-100,38)
          (= (FStar.SizeT.v @x0) @x2))
         ;; def=Prims.fst(322,2-322,58); use=FStar.SizeT.fsti(100,23-100,38)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.nat)
             ;; def=Prims.fst(322,26-322,41); use=FStar.SizeT.fsti(100,23-100,38)
             (= @x3 (FStar.SizeT.v @x0))
             ;; def=FStar.SizeT.fsti(102,20-102,44); use=FStar.SizeT.fsti(100,23-100,38)
             (= (FStar.SizeT.v @x0) @x3)
             ;; def=Prims.fst(645,18-645,23); use=FStar.SizeT.fsti(100,23-100,38)
             (> (BoxInt_proj_0 (Prims.pow2 (BoxInt 32))) (BoxInt_proj_0 (BoxInt 0))))
            ;; def=Prims.fst(648,22-648,28); use=FStar.SizeT.fsti(102,37-102,44)
            (or
             label_1
             ;; def=Prims.fst(648,22-648,28); use=FStar.SizeT.fsti(100,23-100,38)
             (not (= (Prims.pow2 (BoxInt 32)) (BoxInt 0)))))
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

; QUERY ID: (FStar.SizeT.sizet_to_uint32, 1)
; STATUS: unsat
