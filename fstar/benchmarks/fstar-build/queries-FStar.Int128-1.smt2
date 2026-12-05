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

(declare-fun FStar.Int.fits (Term Term) Term)
(declare-fun FStar.Int.int_t (Term) Term)
(declare-fun FStar.Int.max_int (Term) Term)
(declare-fun FStar.Int.min_int (Term) Term)
(declare-fun FStar.Int.size (Term Term) Term)
; Constructor
(declare-fun FStar.Int128.Mk (Term) Term)
; Projector
(declare-fun FStar.Int128.Mk_@v (Term) Term)
(declare-fun FStar.Int128.__proj__Mk__item__v (Term) Term)
(declare-fun FStar.Int128.int_to_t (Term) Term)
; Constructor
(declare-fun FStar.Int128.t () Term)
(declare-fun FStar.Int128.v (Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_45bc05678180f1d1ec5aae9695cd9049 (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_c156ecc6eab05d1687a383ef171435eb (Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
; Discriminator definition
(define-fun is-FStar.Int128.Mk ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 (FStar.Int128.Mk (FStar.Int128.Mk_@v __@x0)))))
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
; Assumption: FStar.Int128.t__uu___haseq
;;; Fact-ids: Name FStar.Int128.t__uu___haseq; Namespace FStar.Int128
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Int128.t)) :named assumption_FStar.Int128.t__uu___haseq))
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
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(28,4-28,6); use=FStar.Int128.fst(28,4-28,6)
  (forall ((@x0 Term))
   (! (= 130 (Term_constr_id (FStar.Int128.Mk @x0)))
    :pattern ((FStar.Int128.Mk @x0))
    :qid constructor_distinct_FStar.Int128.Mk))
  :named constructor_distinct_FStar.Int128.Mk))
; Constructor distinct
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! (= 124 (Term_constr_id FStar.Int128.t)) :named constructor_distinct_FStar.Int128.t))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; data constructor typing elim
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(28,4-28,6); use=FStar.Int128.fst(28,4-28,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Int128.Mk @x1) FStar.Int128.t)
     (HasTypeFuel @u0 @x1 (FStar.Int.int_t (BoxInt 128))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Int128.Mk @x1) FStar.Int128.t))
    :qid data_elim_FStar.Int128.Mk))
  :named data_elim_FStar.Int128.Mk))
; data constructor typing intro
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(28,4-28,6); use=FStar.Int128.fst(28,4-28,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Int.int_t (BoxInt 128)))
     (HasTypeFuel @u0 (FStar.Int128.Mk @x1) FStar.Int128.t))
    :pattern ((HasTypeFuel @u0 (FStar.Int128.Mk @x1) FStar.Int128.t))
    :qid data_typing_intro_FStar.Int128.Mk@tok))
  :named data_typing_intro_FStar.Int128.Mk@tok))
; Equation for FStar.Int.fits
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.Int.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.Int.max_int @x1))))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid equation_FStar.Int.fits))
  :named equation_FStar.Int.fits))
; Equation for FStar.Int.int_t
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.Int.int_t @x0) (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))
    :pattern ((FStar.Int.int_t @x0))
    :qid equation_FStar.Int.int_t))
  :named equation_FStar.Int.int_t))
; Equation for FStar.Int.max_int
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Int.max_int @x0)
     (Prims.op_Subtraction (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt 1)))
    :pattern ((FStar.Int.max_int @x0))
    :qid equation_FStar.Int.max_int))
  :named equation_FStar.Int.max_int))
; Equation for FStar.Int.min_int
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (= (FStar.Int.min_int @x0) (Prims.op_Minus (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1)))))
    :pattern ((FStar.Int.min_int @x0))
    :qid equation_FStar.Int.min_int))
  :named equation_FStar.Int.min_int))
; Equation for FStar.Int.size
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int.size @x0 @x1) (Prims.b2t (FStar.Int.fits @x0 @x1)))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid equation_FStar.Int.size))
  :named equation_FStar.Int.size))
; Equation for FStar.Int128.v
;;; Fact-ids: Name FStar.Int128.v; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(31,4-31,5); use=FStar.Int128.fst(31,4-31,5)
  (forall ((@x0 Term))
   (! (= (FStar.Int128.v @x0) (FStar.Int128.__proj__Mk__item__v @x0))
    :pattern ((FStar.Int128.v @x0))
    :qid equation_FStar.Int128.v))
  :named equation_FStar.Int128.v))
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
; inversion axiom
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(27,5-27,6); use=FStar.Int128.fst(27,5-27,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Int128.t) (is-FStar.Int128.Mk @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Int128.t))
    :qid fuel_guarded_inversion_FStar.Int128.t))
  :named fuel_guarded_inversion_FStar.Int128.t))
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
; haseq for Tm_refine_45bc05678180f1d1ec5aae9695cd9049
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(33,32-33,33); use=FStar.Int128.fst(34,4-34,12)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_45bc05678180f1d1ec5aae9695cd9049 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_45bc05678180f1d1ec5aae9695cd9049 @x0))))
    :qid haseqTm_refine_45bc05678180f1d1ec5aae9695cd9049))
  :named haseqTm_refine_45bc05678180f1d1ec5aae9695cd9049))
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
; haseq for Tm_refine_c156ecc6eab05d1687a383ef171435eb
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))))
    :qid haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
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
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! (HasType FStar.Int128.t Prims.eqtype) :named kinding_FStar.Int128.t@tok))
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
; Lemma: FStar.Int128.uv_inv
;;; Fact-ids: Name FStar.Int128.uv_inv; Namespace FStar.Int128
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Int128.t)
     ;; def=FStar.Int128.fsti(38,11-38,32); use=FStar.Int128.fst(36,4-36,10)
     (= (FStar.Int128.int_to_t (FStar.Int128.v @x0)) @x0))
    :pattern ((FStar.Int128.v @x0))
    :qid lemma_FStar.Int128.uv_inv))
  :named lemma_FStar.Int128.uv_inv))
; Lemma: FStar.Int128.vu_inv
;;; Fact-ids: Name FStar.Int128.vu_inv; Namespace FStar.Int128
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 128)))
     ;; def=FStar.Int128.fsti(42,11-42,32); use=FStar.Int128.fst(38,4-38,10)
     (= (FStar.Int128.v (FStar.Int128.int_to_t @x0)) @x0))
    :pattern ((FStar.Int128.int_to_t @x0))
    :qid lemma_FStar.Int128.vu_inv))
  :named lemma_FStar.Int128.vu_inv))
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
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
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
;;; Fact-ids: Name FStar.Int128.__proj__Mk__item__v; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(28,8-28,9); use=FStar.Int128.fst(28,8-28,9)
  (forall ((@x0 Term))
   (! (= (FStar.Int128.__proj__Mk__item__v @x0) (FStar.Int128.Mk_@v @x0))
    :pattern ((FStar.Int128.__proj__Mk__item__v @x0))
    :qid proj_equation_FStar.Int128.Mk_@v))
  :named proj_equation_FStar.Int128.Mk_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(28,4-28,6); use=FStar.Int128.fst(28,4-28,6)
  (forall ((@x0 Term))
   (! (= (FStar.Int128.Mk_@v (FStar.Int128.Mk @x0)) @x0)
    :pattern ((FStar.Int128.Mk @x0))
    :qid projection_inverse_FStar.Int128.Mk_@v))
  :named projection_inverse_FStar.Int128.Mk_@v))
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
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(33,32-33,33); use=FStar.Int128.fst(34,4-34,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_45bc05678180f1d1ec5aae9695cd9049 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(35,21-35,28); use=FStar.Int128.fst(34,4-34,12)
      (= (FStar.Int128.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_45bc05678180f1d1ec5aae9695cd9049 @x2)))
    :qid refinement_interpretation_Tm_refine_45bc05678180f1d1ec5aae9695cd9049))
  :named refinement_interpretation_Tm_refine_45bc05678180f1d1ec5aae9695cd9049))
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
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
      (Valid
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
       (FStar.Int.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2)))
    :qid refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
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
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement kinding
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(33,32-33,33); use=FStar.Int128.fst(34,4-34,12)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_45bc05678180f1d1ec5aae9695cd9049 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_45bc05678180f1d1ec5aae9695cd9049 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_45bc05678180f1d1ec5aae9695cd9049))
  :named refinement_kinding_Tm_refine_45bc05678180f1d1ec5aae9695cd9049))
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
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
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
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128; Name FStar.Int128.Mk; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(28,4-28,6); use=FStar.Int128.fst(28,4-28,6)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Int128.Mk @x1) FStar.Int128.t)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Int128.Mk @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Int128.Mk @x1) FStar.Int128.t))
    :qid subterm_ordering_FStar.Int128.Mk))
  :named subterm_ordering_FStar.Int128.Mk))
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
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid typing_FStar.Int.fits))
  :named typing_FStar.Int.fits))
; free var typing
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.int_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.Int.int_t @x0))
    :qid typing_FStar.Int.int_t))
  :named typing_FStar.Int.int_t))
; free var typing
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.max_int @x0) Prims.int))
    :pattern ((FStar.Int.max_int @x0))
    :qid typing_FStar.Int.max_int))
  :named typing_FStar.Int.max_int))
; free var typing
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.min_int @x0) Prims.int))
    :pattern ((FStar.Int.min_int @x0))
    :qid typing_FStar.Int.min_int))
  :named typing_FStar.Int.min_int))
; free var typing
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.size @x0 @x1) Prims.prop))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid typing_FStar.Int.size))
  :named typing_FStar.Int.size))
; free var typing
;;; Fact-ids: Name FStar.Int128.__proj__Mk__item__v; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(28,8-28,9); use=FStar.Int128.fst(28,8-28,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Int128.t)
     (HasType (FStar.Int128.__proj__Mk__item__v @x0) (FStar.Int.int_t (BoxInt 128))))
    :pattern ((FStar.Int128.__proj__Mk__item__v @x0))
    :qid typing_FStar.Int128.__proj__Mk__item__v))
  :named typing_FStar.Int128.__proj__Mk__item__v))
; free var typing
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(34,4-34,12); use=FStar.Int128.fst(34,4-34,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 128)))
     (HasType (FStar.Int128.int_to_t @x0) (Tm_refine_45bc05678180f1d1ec5aae9695cd9049 @x0)))
    :pattern ((FStar.Int128.int_to_t @x0))
    :qid typing_FStar.Int128.int_to_t))
  :named typing_FStar.Int128.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int128.v; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(31,4-31,5); use=FStar.Int128.fst(31,4-31,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Int128.t)
     (HasType (FStar.Int128.v @x0) (FStar.Int.int_t (BoxInt 128))))
    :pattern ((FStar.Int128.v @x0))
    :qid typing_FStar.Int128.v))
  :named typing_FStar.Int128.v))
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
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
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
(declare-fun Tm_refine_8151b9d7d6bb39b457a52a876c55c990 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(99,19-99,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8151b9d7d6bb39b457a52a876c55c990 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8151b9d7d6bb39b457a52a876c55c990 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8151b9d7d6bb39b457a52a876c55c990))
  :named refinement_kinding_Tm_refine_8151b9d7d6bb39b457a52a876c55c990))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(99,19-99,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8151b9d7d6bb39b457a52a876c55c990 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(100,13-100,21); use=FStar.Int128.fsti(99,37-99,41)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x2)))
      ;; def=FStar.Int128.fsti(100,25-100,39); use=FStar.Int128.fsti(99,37-99,41)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 128)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8151b9d7d6bb39b457a52a876c55c990 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8151b9d7d6bb39b457a52a876c55c990))
  :named refinement_interpretation_Tm_refine_8151b9d7d6bb39b457a52a876c55c990))
; haseq for Tm_refine_8151b9d7d6bb39b457a52a876c55c990
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(99,19-99,43)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8151b9d7d6bb39b457a52a876c55c990 @x0 @x1)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8151b9d7d6bb39b457a52a876c55c990 @x0 @x1))))
    :qid haseqTm_refine_8151b9d7d6bb39b457a52a876c55c990))
  :named haseqTm_refine_8151b9d7d6bb39b457a52a876c55c990))
(declare-fun Tm_refine_9bbe784ffb7144659a8d7530df12730c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_9bbe784ffb7144659a8d7530df12730c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(367,25-367,44); use=FStar.Int128.fsti(99,19-99,43)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t (BoxInt 128)))
      ;; def=FStar.Int.fsti(367,36-367,42); use=FStar.Int128.fsti(99,19-99,43)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c))
    :qid refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
  :named refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; haseq for Tm_refine_9bbe784ffb7144659a8d7530df12730c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9bbe784ffb7144659a8d7530df12730c))
   (Valid (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
  :named haseqTm_refine_9bbe784ffb7144659a8d7530df12730c))
; Encoding query formula : forall (a: FStar.Int128.t)
;   (s: FStar.UInt32.t)
;   (c: _: FStar.Int128.t{0 <= FStar.Int128.v a /\ FStar.UInt32.v s < 128}).
;   (* - Could not prove post-condition *)
;   Prims.hasEq (FStar.Int.int_t 128) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.Int.int_t 128 ==>
;       0 <= FStar.Int128.v a /\
;       (forall (return_val: a: FStar.Int.int_t 128 {0 <= a}).
;           return_val == FStar.Int128.v a ==>
;           FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int128.shift_right’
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
   ;; def=FStar.Int128.fsti(99,0-101,69); use=FStar.Int128.fsti(99,0-101,69)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Int128.t)
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (Tm_refine_8151b9d7d6bb39b457a52a876c55c990 @x0 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(99,19-99,43)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(101,31-101,42)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(99,19-99,43)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(99,19-99,43)
         (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(99,19-99,43)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(99,19-99,43)
           (= @x3 (FStar.Int.int_t (BoxInt 128))))
          ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(99,19-99,43)
          (and
           ;; def=FStar.Int.fsti(367,36-367,42); use=FStar.Int128.fsti(101,43-101,48)
           (or
            label_2
            ;; def=FStar.Int.fsti(367,36-367,42); use=FStar.Int128.fsti(99,19-99,43)
            (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0))))
           ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(99,19-99,43)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
               ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(99,19-99,43)
               (= @x4 (FStar.Int128.v @x0))
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(99,19-99,43)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(99,19-99,43)
                (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(101,49-101,61)
              (or
               label_3
               ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(99,19-99,43)
               (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int128.shift_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.bv_t (Term) Term)
(declare-fun FStar.BitVector.shift_right_vec (Term Term Term) Term)
(declare-fun FStar.BitVector.zero_vec (Term) Term)
(declare-fun FStar.Int.from_uint (Term Term) Term)
(declare-fun FStar.Int.from_vec (Term Term) Term)
(declare-fun FStar.Int.shift_right (Term Term Term) Term)
(declare-fun FStar.Int.to_uint (Term Term) Term)
(declare-fun FStar.Int.to_vec (Term Term) Term)
(declare-fun FStar.Int.zero (Term) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.UInt.from_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.from_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.to_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.UInt.to_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.UInt.zero (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Division (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_150c87740acaa31f788a9e84dd5820c2 (Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_34425c23b534b8a294f8f063dd9faa4b (Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d (Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c0ec47abc53a2509e744dad22ccf8191 (Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f9945c9851ba67924155357268d171eb (Term) Term)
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
;;; Fact-ids: Name FStar.Seq.Base.seq; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(23,8-23,11); use=FStar.Seq.Base.fsti(23,8-23,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Seq.Base.seq))
  :named constructor_distinct_FStar.Seq.Base.seq))
; Equation for FStar.BitVector.bv_t
;;; Fact-ids: Name FStar.BitVector.bv_t; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(31,5-31,9); use=FStar.BitVector.fsti(31,5-31,9)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.bv_t @x0) (Tm_refine_150c87740acaa31f788a9e84dd5820c2 @x0))
    :pattern ((FStar.BitVector.bv_t @x0))
    :qid equation_FStar.BitVector.bv_t))
  :named equation_FStar.BitVector.bv_t))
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
; Equation for FStar.Int.from_uint
;;; Fact-ids: Name FStar.Int.from_uint; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(163,4-163,13); use=FStar.Int.fsti(163,4-163,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.from_uint @x0 @x1)
     (let ((@lb2 (Prims.op_LessThanOrEqual @x1 (FStar.Int.max_int @x0))))
      (ite (= @lb2 (BoxBool true)) @x1 (Prims.op_Subtraction @x1 (Prims.pow2 @x0)))))
    :pattern ((FStar.Int.from_uint @x0 @x1))
    :qid equation_FStar.Int.from_uint))
  :named equation_FStar.Int.from_uint))
; Equation for FStar.Int.from_vec
;;; Fact-ids: Name FStar.Int.from_vec; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(178,4-178,12); use=FStar.Int.fsti(178,4-178,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.from_vec @x0 @x1)
     (let ((@lb2 (Prims.op_LessThan (FStar.Int.max_int @x0) (FStar.UInt.from_vec @x0 @x1))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Subtraction (FStar.UInt.from_vec @x0 @x1) (Prims.pow2 @x0))
       (FStar.UInt.from_vec @x0 @x1))))
    :pattern ((FStar.Int.from_vec @x0 @x1))
    :qid equation_FStar.Int.from_vec))
  :named equation_FStar.Int.from_vec))
; Equation for FStar.Int.shift_right
;;; Fact-ids: Name FStar.Int.shift_right; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(367,4-367,15); use=FStar.Int.fsti(367,4-367,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.shift_right @x0 @x1 @x2)
     (FStar.Int.from_vec @x0 (FStar.BitVector.shift_right_vec @x0 (FStar.Int.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.Int.shift_right @x0 @x1 @x2))
    :qid equation_FStar.Int.shift_right))
  :named equation_FStar.Int.shift_right))
; Equation for FStar.Int.to_uint
;;; Fact-ids: Name FStar.Int.to_uint; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(160,4-160,11); use=FStar.Int.fsti(160,4-160,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.to_uint @x0 @x1)
     (let ((@lb2 (Prims.op_LessThanOrEqual (BoxInt 0) @x1)))
      (ite (= @lb2 (BoxBool true)) @x1 (Prims.op_Addition @x1 (Prims.pow2 @x0)))))
    :pattern ((FStar.Int.to_uint @x0 @x1))
    :qid equation_FStar.Int.to_uint))
  :named equation_FStar.Int.to_uint))
; Equation for FStar.Int.to_vec
;;; Fact-ids: Name FStar.Int.to_vec; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(175,4-175,10); use=FStar.Int.fsti(175,4-175,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int.to_vec @x0 @x1) (FStar.UInt.to_vec @x0 (FStar.Int.to_uint @x0 @x1)))
    :pattern ((FStar.Int.to_vec @x0 @x1))
    :qid equation_FStar.Int.to_vec))
  :named equation_FStar.Int.to_vec))
; Equation for FStar.Int.zero
;;; Fact-ids: Name FStar.Int.zero; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(62,4-62,8); use=FStar.Int.fsti(62,4-62,8)
  (forall ((@x0 Term))
   (! (= (FStar.Int.zero @x0) (BoxInt 0))
    :pattern ((FStar.Int.zero @x0))
    :qid equation_FStar.Int.zero))
  :named equation_FStar.Int.zero))
; Equation for FStar.UInt.zero
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.zero @x0) (BoxInt 0))
    :pattern ((FStar.UInt.zero @x0))
    :qid equation_FStar.UInt.zero))
  :named equation_FStar.UInt.zero))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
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
; haseq for Tm_refine_f9945c9851ba67924155357268d171eb
;;; Fact-ids: Name FStar.Int.shift_left; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(363,24-363,43); use=FStar.Int.fsti(363,24-363,43)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f9945c9851ba67924155357268d171eb @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f9945c9851ba67924155357268d171eb @x0))))
    :qid haseqTm_refine_f9945c9851ba67924155357268d171eb))
  :named haseqTm_refine_f9945c9851ba67924155357268d171eb))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; Lemma: FStar.Int.inverse_aux
;;; Fact-ids: Name FStar.Int.inverse_aux; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.Int.fsti(189,33-189,78); use=FStar.Int.fsti(189,33-189,78)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.Int.to_vec @x0 (FStar.Int.from_vec @x0 @x1))
       @x2)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.Int.to_vec @x0 (FStar.Int.from_vec @x0 @x1))
       @x2))
    :qid lemma_FStar.Int.inverse_aux))
  :named lemma_FStar.Int.inverse_aux))
; Lemma: FStar.Int.inverse_num_lemma
;;; Fact-ids: Name FStar.Int.inverse_num_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
     ;; def=FStar.Int.fsti(197,33-197,60); use=FStar.Int.fsti(197,33-197,60)
     (= @x1 (FStar.Int.from_vec @x0 (FStar.Int.to_vec @x0 @x1))))
    :pattern ((FStar.Int.from_vec @x0 (FStar.Int.to_vec @x0 @x1)))
    :qid lemma_FStar.Int.inverse_num_lemma))
  :named lemma_FStar.Int.inverse_num_lemma))
; Lemma: FStar.Int.inverse_vec_lemma
;;; Fact-ids: Name FStar.Int.inverse_vec_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.Int.fsti(193,33-193,66); use=FStar.Int.fsti(193,33-193,66)
     (Valid
      ;; def=FStar.Int.fsti(193,33-193,66); use=FStar.Int.fsti(193,33-193,66)
      (FStar.Seq.Base.equal
       U_zero
       Prims.bool
       @x1
       (FStar.Int.to_vec @x0 (FStar.Int.from_vec @x0 @x1)))))
    :pattern ((FStar.Int.to_vec @x0 (FStar.Int.from_vec @x0 @x1)))
    :qid lemma_FStar.Int.inverse_vec_lemma))
  :named lemma_FStar.Int.inverse_vec_lemma))
; Lemma: FStar.Int.to_uint_injective
;;; Fact-ids: Name FStar.Int.to_uint_injective; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
     ;; def=FStar.Int.fsti(167,20-167,46); use=FStar.Int.fsti(167,20-167,46)
     (= (FStar.Int.from_uint @x0 (FStar.Int.to_uint @x0 @x1)) @x1))
    :pattern ((FStar.Int.to_uint @x0 @x1))
    :qid lemma_FStar.Int.to_uint_injective))
  :named lemma_FStar.Int.to_uint_injective))
; Lemma: FStar.Int.zero_from_vec_lemma
;;; Fact-ids: Name FStar.Int.zero_from_vec_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.Int.fsti(212,33-212,64); use=FStar.Int.fsti(212,33-212,64)
     (= (FStar.Int.from_vec @x0 (FStar.BitVector.zero_vec @x0)) (FStar.Int.zero @x0)))
    :pattern ((FStar.Int.from_vec @x0 (FStar.BitVector.zero_vec @x0)))
    :qid lemma_FStar.Int.zero_from_vec_lemma))
  :named lemma_FStar.Int.zero_from_vec_lemma))
; Lemma: FStar.Int.zero_to_vec_lemma
;;; Fact-ids: Name FStar.Int.zero_to_vec_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.Int.fsti(208,33-208,82); use=FStar.Int.fsti(208,33-208,82)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.Int.to_vec @x0 (FStar.Int.zero @x0)) @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.zero_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.Int.to_vec @x0 (FStar.Int.zero @x0)) @x1))
    :qid lemma_FStar.Int.zero_to_vec_lemma))
  :named lemma_FStar.Int.zero_to_vec_lemma))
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
;;; Fact-ids: Name FStar.Int.shift_left; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(363,24-363,43); use=FStar.Int.fsti(363,24-363,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f9945c9851ba67924155357268d171eb @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2))
      ;; def=FStar.Int.fsti(363,35-363,41); use=FStar.Int.fsti(363,35-363,41)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f9945c9851ba67924155357268d171eb @x2)))
    :qid refinement_interpretation_Tm_refine_f9945c9851ba67924155357268d171eb))
  :named refinement_interpretation_Tm_refine_f9945c9851ba67924155357268d171eb))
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
;;; Fact-ids: Name FStar.UInt.index_to_vec_ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(430,41-430,54); use=FStar.UInt.fsti(430,41-430,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
  :named refinement_kinding_Tm_refine_7e0b9b2dbca36eab00de093c1b701c6d))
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
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; refinement kinding
;;; Fact-ids: Name FStar.Int.shift_left; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(363,24-363,43); use=FStar.Int.fsti(363,24-363,43)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f9945c9851ba67924155357268d171eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f9945c9851ba67924155357268d171eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f9945c9851ba67924155357268d171eb))
  :named refinement_kinding_Tm_refine_f9945c9851ba67924155357268d171eb))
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
;;; Fact-ids: Name FStar.Int.from_uint; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(163,4-163,13); use=FStar.Int.fsti(163,4-163,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.Int.from_uint @x0 @x1) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.from_uint @x0 @x1))
    :qid typing_FStar.Int.from_uint))
  :named typing_FStar.Int.from_uint))
; free var typing
;;; Fact-ids: Name FStar.Int.from_vec; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(178,4-178,12); use=FStar.Int.fsti(178,4-178,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.Int.from_vec @x0 @x1) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.from_vec @x0 @x1))
    :qid typing_FStar.Int.from_vec))
  :named typing_FStar.Int.from_vec))
; free var typing
;;; Fact-ids: Name FStar.Int.shift_right; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(367,4-367,15); use=FStar.Int.fsti(367,4-367,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (Tm_refine_f9945c9851ba67924155357268d171eb @x0))
      (HasType @x2 Prims.nat))
     (HasType (FStar.Int.shift_right @x0 @x1 @x2) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.shift_right @x0 @x1 @x2))
    :qid typing_FStar.Int.shift_right))
  :named typing_FStar.Int.shift_right))
; free var typing
;;; Fact-ids: Name FStar.Int.to_uint; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(160,4-160,11); use=FStar.Int.fsti(160,4-160,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.to_uint @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.Int.to_uint @x0 @x1))
    :qid typing_FStar.Int.to_uint))
  :named typing_FStar.Int.to_uint))
; free var typing
;;; Fact-ids: Name FStar.Int.to_vec; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(175,4-175,10); use=FStar.Int.fsti(175,4-175,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.to_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.Int.to_vec @x0 @x1))
    :qid typing_FStar.Int.to_vec))
  :named typing_FStar.Int.to_vec))
; free var typing
;;; Fact-ids: Name FStar.Int.zero; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(62,4-62,8); use=FStar.Int.fsti(62,4-62,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.zero @x0) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.zero @x0))
    :qid typing_FStar.Int.zero))
  :named typing_FStar.Int.zero))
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
;;; Fact-ids: Name FStar.UInt.zero; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(57,4-57,8); use=FStar.UInt.fsti(57,4-57,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.zero @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.zero @x0))
    :qid typing_FStar.UInt.zero))
  :named typing_FStar.UInt.zero))
; free var typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9bbe784ffb7144659a8d7530df12730c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_9bbe784ffb7144659a8d7530df12730c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(367,25-367,44); use=FStar.Int128.fst(66,26-66,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t (BoxInt 128)))
      ;; def=FStar.Int.fsti(367,36-367,42); use=FStar.Int128.fst(66,26-66,37)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c))
    :qid refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
  :named refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; haseq for Tm_refine_9bbe784ffb7144659a8d7530df12730c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9bbe784ffb7144659a8d7530df12730c))
   (Valid (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
  :named haseqTm_refine_9bbe784ffb7144659a8d7530df12730c))
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.Int128.t).
;     0 <= FStar.Int128.v a /\ FStar.UInt32.v s < 128 /\
;     (forall (pure_result: FStar.Int128.t).
;         FStar.Int.shift_right (FStar.Int128.v a) (FStar.UInt32.v s) = FStar.Int128.v pure_result ==>
;         p pure_result) ==>
;     0 <= FStar.Int128.v a /\
;     (forall (return_val: a: FStar.Int.int_t 128 {0 <= a}).
;         return_val == FStar.Int128.v a ==>
;         (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == FStar.UInt32.v s ==>
;             (forall (any_result: FStar.Int.int_t 128).
;                 FStar.Int.shift_right (FStar.Int128.v a) (FStar.UInt32.v s) == any_result ==>
;                 (forall (any_result: FStar.Int128.t).
;                     any_result ==
;                     FStar.Int128.Mk (FStar.Int.shift_right (FStar.Int128.v a) (FStar.UInt32.v s)) ==>
;                     (forall (return_val: FStar.Int128.t). return_val == any_result ==> p return_val)
;                 ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_right’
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.Int128.t) (HasType @x1 (FStar.UInt32.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.Int128.t))
          ;; def=FStar.Int128.fsti(100,13-100,21); use=FStar.Int128.fst(66,22-66,57)
          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0)))
          ;; def=FStar.Int128.fsti(100,25-100,39); use=FStar.Int128.fst(66,22-66,57)
          (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 128)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fst(66,22-66,57)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.Int128.t))
              ;; def=FStar.Int128.fsti(101,21-101,67); use=FStar.Int128.fst(66,22-66,57)
              (or
               label_2
               ;; def=FStar.Int128.fsti(101,21-101,67); use=FStar.Int128.fst(66,22-66,57)
               (=
                (FStar.Int.shift_right (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                (FStar.Int128.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(66,22-66,57)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(66,22-66,57)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(66,22-66,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(66,22-66,57)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fst(66,22-66,57)
         (and
          ;; def=FStar.Int.fsti(367,36-367,42); use=FStar.Int128.fst(66,38-66,43)
          (or
           label_3
           ;; def=FStar.Int.fsti(367,36-367,42); use=FStar.Int128.fst(66,38-66,43)
           (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fst(66,22-66,57)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fst(66,22-66,57)
              (= @x3 (FStar.Int128.v @x0)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fst(66,22-66,57)
             (and
              (implies
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(66,44-66,56)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(66,44-66,56)
                (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(66,44-66,56)
               (or
                label_4
                ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(66,44-66,56)
                (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fst(66,22-66,57)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fst(66,22-66,57)
                  (= @x4 (FStar.UInt32.v @x1)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(66,22-66,57)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.Int.int_t (BoxInt 128)))
                     ;; def=FStar.Int128.fst(28,8-66,57); use=FStar.Int128.fst(66,22-66,57)
                     (=
                      (FStar.Int.shift_right (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                      @x5))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(66,22-66,57)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 FStar.Int128.t)
                        ;; def=FStar.Int128.fst(66,22-66,57); use=FStar.Int128.fst(66,22-66,57)
                        (=
                         @x6
                         (FStar.Int128.Mk
                          (FStar.Int.shift_right
                           (BoxInt 128)
                           (FStar.Int128.v @x0)
                           (FStar.UInt32.v @x1)))))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 FStar.Int128.t)
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (= @x7 @x6))
                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                          (Valid
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (ApplyTT @x2 @x7)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4))))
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

; QUERY ID: (FStar.Int128.shift_right, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_and (Term Term) Term)
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
(push) ;; push{1
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(104,18-104,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea))
  :named refinement_kinding_Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(104,18-104,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(105,13-105,21); use=FStar.Int128.fsti(104,36-104,40)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x2)))
      ;; def=FStar.Int128.fsti(105,25-105,61); use=FStar.Int128.fsti(104,36-104,40)
      (<=
       (BoxInt_proj_0 (Prims.op_Star (FStar.Int128.v @x2) (Prims.pow2 (FStar.UInt32.v @x3))))
       (BoxInt_proj_0 (FStar.Int.max_int (BoxInt 128))))
      ;; def=FStar.Int128.fsti(105,65-105,79); use=FStar.Int128.fsti(104,36-104,40)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x3)) (BoxInt_proj_0 (BoxInt 128)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea))
  :named refinement_interpretation_Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea))
; haseq for Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(104,18-104,42)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea @x0 @x1)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea @x0 @x1))))
    :qid haseqTm_refine_56633bd4fde78221cfb1aa6d2ea15fea))
  :named haseqTm_refine_56633bd4fde78221cfb1aa6d2ea15fea))
(declare-fun Tm_refine_9bbe784ffb7144659a8d7530df12730c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_9bbe784ffb7144659a8d7530df12730c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(363,24-363,43); use=FStar.Int128.fsti(104,18-104,42)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t (BoxInt 128)))
      ;; def=FStar.Int.fsti(363,35-363,41); use=FStar.Int128.fsti(104,18-104,42)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c))
    :qid refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
  :named refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; haseq for Tm_refine_9bbe784ffb7144659a8d7530df12730c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9bbe784ffb7144659a8d7530df12730c))
   (Valid (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
  :named haseqTm_refine_9bbe784ffb7144659a8d7530df12730c))
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t).
;   (0 <= FStar.Int128.v a ==> FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;   (forall (any_result: Prims.prop).
;       (0 <= FStar.Int128.v a) /\
;       (FStar.Int128.v a * Prims.pow2 (FStar.UInt32.v s) <= FStar.Int.max_int 128) /\
;       (FStar.UInt32.v s < 128) ==
;       any_result ==>
;       (forall (_: FStar.Int128.t).
;           0 <= FStar.Int128.v a ==> FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;       (forall (c:
;           _:
;           FStar.Int128.t
;             { 0 <= FStar.Int128.v a /\
;               FStar.Int128.v a * Prims.pow2 (FStar.UInt32.v s) <= FStar.Int.max_int 128 /\
;               FStar.UInt32.v s < 128 }).
;           (* - Could not prove post-condition *)
;           Prims.hasEq (FStar.Int.int_t 128) /\
;           (forall (return_val: Prims.eqtype).
;               return_val == FStar.Int.int_t 128 ==>
;               0 <= FStar.Int128.v a /\
;               (forall (return_val: a: FStar.Int.int_t 128 {0 <= a}).
;                   return_val == FStar.Int128.v a ==>
;                   FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int128.shift_left’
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
   ;; def=FStar.Int128.fsti(104,0-106,68); use=FStar.Int128.fsti(104,0-106,68)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.Int128.t) (HasType @x1 (FStar.UInt32.t Dummy_value)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(104,18-104,42)
      (and
       (implies
        (and
         ;; def=FStar.Int128.fsti(105,13-105,21); use=FStar.Int128.fsti(104,18-104,42)
         (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0)))
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(104,18-104,42)
         (Valid
          ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(104,18-104,42)
          (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
        ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(105,36-105,48)
        (or
         label_1
         ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(104,18-104,42)
         (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fsti(104,18-104,42)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 Prims.prop)
           ;; def=Prims.fst(407,23-407,26); use=FStar.Int128.fsti(104,18-104,42)
           (=
            (Prims.l_and
             (Prims.l_and
              (Prims.b2t (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.Int128.v @x0)))
              (Prims.b2t
               (Prims.op_LessThanOrEqual
                (Prims.op_Star (FStar.Int128.v @x0) (Prims.pow2 (FStar.UInt32.v @x1)))
                (FStar.Int.max_int (BoxInt 128)))))
             (Prims.b2t (Prims.op_LessThan (FStar.UInt32.v @x1) (BoxInt 128))))
            @x2))
          ;; def=FStar.Int128.fsti(104,18-104,42); use=FStar.Int128.fsti(104,18-104,42)
          (and
           ;; def=FStar.Int128.fsti(106,21-106,66); use=FStar.Int128.fsti(104,18-104,42)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 FStar.Int128.t)
               ;; def=FStar.Int128.fsti(105,13-105,21); use=FStar.Int128.fsti(104,18-104,42)
               (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0)))
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(104,18-104,42)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(104,18-104,42)
                (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
              ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(104,36-104,40)
              (or
               label_2
               ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(104,18-104,42)
               (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
             :qid @query.2))
           ;; def=FStar.Int128.fsti(104,18-104,42); use=FStar.Int128.fsti(104,18-104,42)
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (Tm_refine_56633bd4fde78221cfb1aa6d2ea15fea @x0 @x1))
              ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(104,18-104,42)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(106,31-106,41)
               (or
                label_3
                ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(104,18-104,42)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(104,18-104,42)
                 (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(104,18-104,42)
               (forall ((@x4 Term))
                (! (implies
                  (and
                   (HasType @x4 Prims.eqtype)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(104,18-104,42)
                   (= @x4 (FStar.Int.int_t (BoxInt 128))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(104,18-104,42)
                  (and
                   ;; def=FStar.Int.fsti(363,35-363,41); use=FStar.Int128.fsti(106,42-106,47)
                   (or
                    label_4
                    ;; def=FStar.Int.fsti(363,35-363,41); use=FStar.Int128.fsti(104,18-104,42)
                    (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0))))
                   ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(104,18-104,42)
                   (forall ((@x5 Term))
                    (! (implies
                      (and
                       (HasType @x5 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
                       ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(104,18-104,42)
                       (= @x5 (FStar.Int128.v @x0))
                       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(104,18-104,42)
                       (Valid
                        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(104,18-104,42)
                        (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
                      ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(106,48-106,60)
                      (or
                       label_5
                       ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(104,18-104,42)
                       (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
                     :qid @query.5))))
                 :qid @query.4))))
             :qid @query.3))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int128.shift_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.shift_left_vec (Term Term Term) Term)
(declare-fun FStar.Int.op_At_Percent (Term Term) Term)
(declare-fun FStar.Int.shift_left (Term Term Term) Term)
(declare-fun Tm_refine_6ccf0869e6825997ab860bb25791c11f (Term Term) Term)
(declare-fun Tm_refine_6f861454c283cab7fef581bd2f2d57c5 () Term)
(declare-fun Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 (Term Term) Term)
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
; Equation for FStar.Int.op_At_Percent
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,4-57,17); use=FStar.Int.fsti(57,4-57,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.op_At_Percent @x0 @x1)
     (let
       ((@lb2
         (Prims.op_GreaterThanOrEqual (Prims.op_Modulus @x0 @x1) (Prims.op_Division @x1 (BoxInt 2)))))
      (ite
       (= @lb2 (BoxBool true))
       (Prims.op_Subtraction (Prims.op_Modulus @x0 @x1) @x1)
       (Prims.op_Modulus @x0 @x1))))
    :pattern ((FStar.Int.op_At_Percent @x0 @x1))
    :qid equation_FStar.Int.op_At_Percent))
  :named equation_FStar.Int.op_At_Percent))
; Equation for FStar.Int.shift_left
;;; Fact-ids: Name FStar.Int.shift_left; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(363,4-363,14); use=FStar.Int.fsti(363,4-363,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.shift_left @x0 @x1 @x2)
     (FStar.Int.from_vec @x0 (FStar.BitVector.shift_left_vec @x0 (FStar.Int.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.Int.shift_left @x0 @x1 @x2))
    :qid equation_FStar.Int.shift_left))
  :named equation_FStar.Int.shift_left))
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
; haseq for Tm_refine_6f861454c283cab7fef581bd2f2d57c5
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_6f861454c283cab7fef581bd2f2d57c5))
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
; Lemma: FStar.Int.shift_left_value_lemma
;;; Fact-ids: Name FStar.Int.shift_left_value_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (Tm_refine_f9945c9851ba67924155357268d171eb @x0))
      (HasType @x2 Prims.nat))
     ;; def=FStar.Int.fsti(400,17-400,59); use=FStar.Int.fsti(400,17-400,59)
     (=
      (FStar.Int.shift_left @x0 @x1 @x2)
      (FStar.Int.op_At_Percent
       (Prims.op_Star @x1 (Prims.pow2.fuel_instrumented ZFuel @x2))
       (Prims.pow2.fuel_instrumented ZFuel @x0))))
    :pattern ((FStar.Int.shift_left @x0 @x1 @x2))
    :qid lemma_FStar.Int.shift_left_value_lemma))
  :named lemma_FStar.Int.shift_left_value_lemma))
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
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,26-57,46); use=FStar.Int.fsti(57,26-57,46)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(57,33-57,36); use=FStar.Int.fsti(57,33-57,36)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Int.fsti(57,39-57,44); use=FStar.Int.fsti(57,39-57,44)
      (= (Prims.op_Modulus @x1 (BoxInt 2)) (BoxInt 0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
    :qid refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
  :named refinement_interpretation_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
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
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! (HasType Tm_refine_6f861454c283cab7fef581bd2f2d57c5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
; refinement kinding
;;; Fact-ids: Name FStar.BitVector.shift_left_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(141,58-141,86); use=FStar.BitVector.fsti(141,58-141,86)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
  :named refinement_kinding_Tm_refine_e8e1ad4b2203cd724d5b8b2dba0a5826))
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
;;; Fact-ids: Name FStar.Int.op_At_Percent; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(57,4-57,17); use=FStar.Int.fsti(57,4-57,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Tm_refine_6f861454c283cab7fef581bd2f2d57c5))
     (HasType (FStar.Int.op_At_Percent @x0 @x1) Prims.int))
    :pattern ((FStar.Int.op_At_Percent @x0 @x1))
    :qid typing_FStar.Int.op_At_Percent))
  :named typing_FStar.Int.op_At_Percent))
; free var typing
;;; Fact-ids: Name FStar.Int.shift_left; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(363,4-363,14); use=FStar.Int.fsti(363,4-363,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (Tm_refine_f9945c9851ba67924155357268d171eb @x0))
      (HasType @x2 Prims.nat))
     (HasType (FStar.Int.shift_left @x0 @x1 @x2) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.shift_left @x0 @x1 @x2))
    :qid typing_FStar.Int.shift_left))
  :named typing_FStar.Int.shift_left))
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_9bbe784ffb7144659a8d7530df12730c () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_9bbe784ffb7144659a8d7530df12730c (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(363,24-363,43); use=FStar.Int128.fst(68,25-68,35)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int.int_t (BoxInt 128)))
      ;; def=FStar.Int.fsti(363,35-363,41); use=FStar.Int128.fst(68,25-68,35)
      (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9bbe784ffb7144659a8d7530df12730c))
    :qid refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
  :named refinement_interpretation_Tm_refine_9bbe784ffb7144659a8d7530df12730c))
; haseq for Tm_refine_9bbe784ffb7144659a8d7530df12730c
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9bbe784ffb7144659a8d7530df12730c))
   (Valid (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
  :named haseqTm_refine_9bbe784ffb7144659a8d7530df12730c))
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.Int128.t).
;     0 <= FStar.Int128.v a /\
;     FStar.Int128.v a * Prims.pow2 (FStar.UInt32.v s) <= FStar.Int.max_int 128 /\
;     FStar.UInt32.v s < 128 /\
;     (forall (pure_result: FStar.Int128.t).
;         FStar.Int.shift_left (FStar.Int128.v a) (FStar.UInt32.v s) = FStar.Int128.v pure_result ==>
;         p pure_result) ==>
;     0 <= FStar.Int128.v a /\
;     (forall (return_val: a: FStar.Int.int_t 128 {0 <= a}).
;         return_val == FStar.Int128.v a ==>
;         (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;         (forall (return_val: Prims.nat).
;             return_val == FStar.UInt32.v s ==>
;             (forall (any_result: FStar.Int.int_t 128).
;                 FStar.Int.shift_left (FStar.Int128.v a) (FStar.UInt32.v s) == any_result ==>
;                 (forall (any_result: FStar.Int128.t).
;                     any_result ==
;                     FStar.Int128.Mk (FStar.Int.shift_left (FStar.Int128.v a) (FStar.UInt32.v s)) ==>
;                     (forall (return_val: FStar.Int128.t). return_val == any_result ==> p return_val)
;                 ))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_left’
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.Int128.t) (HasType @x1 (FStar.UInt32.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.Int128.t))
          ;; def=FStar.Int128.fsti(105,13-105,21); use=FStar.Int128.fst(68,21-68,55)
          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0)))
          ;; def=FStar.Int128.fsti(105,25-105,61); use=FStar.Int128.fst(68,21-68,55)
          (<=
           (BoxInt_proj_0 (Prims.op_Star (FStar.Int128.v @x0) (Prims.pow2 (FStar.UInt32.v @x1))))
           (BoxInt_proj_0 (FStar.Int.max_int (BoxInt 128))))
          ;; def=FStar.Int128.fsti(105,65-105,79); use=FStar.Int128.fst(68,21-68,55)
          (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 128)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fst(68,21-68,55)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.Int128.t))
              ;; def=FStar.Int128.fsti(106,21-106,66); use=FStar.Int128.fst(68,21-68,55)
              (or
               label_2
               ;; def=FStar.Int128.fsti(106,21-106,66); use=FStar.Int128.fst(68,21-68,55)
               (=
                (FStar.Int.shift_left (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                (FStar.Int128.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(68,21-68,55)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(68,21-68,55)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(68,21-68,55)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(68,21-68,55)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fst(68,21-68,55)
         (and
          ;; def=FStar.Int.fsti(363,35-363,41); use=FStar.Int128.fst(68,36-68,41)
          (or
           label_3
           ;; def=FStar.Int.fsti(363,35-363,41); use=FStar.Int128.fst(68,36-68,41)
           (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fst(68,21-68,55)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Tm_refine_9bbe784ffb7144659a8d7530df12730c)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fst(68,21-68,55)
              (= @x3 (FStar.Int128.v @x0)))
             ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fst(68,21-68,55)
             (and
              (implies
               ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(68,42-68,54)
               (Valid
                ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(68,42-68,54)
                (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
               ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(68,42-68,54)
               (or
                label_4
                ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(68,42-68,54)
                (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
              ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fst(68,21-68,55)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType @x4 Prims.nat)
                  ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fst(68,21-68,55)
                  (= @x4 (FStar.UInt32.v @x1)))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(68,21-68,55)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (FStar.Int.int_t (BoxInt 128)))
                     ;; def=FStar.Int128.fst(28,8-68,55); use=FStar.Int128.fst(68,21-68,55)
                     (=
                      (FStar.Int.shift_left (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                      @x5))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(68,21-68,55)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 FStar.Int128.t)
                        ;; def=FStar.Int128.fst(68,21-68,55); use=FStar.Int128.fst(68,21-68,55)
                        (=
                         @x6
                         (FStar.Int128.Mk
                          (FStar.Int.shift_left
                           (BoxInt 128)
                           (FStar.Int128.v @x0)
                           (FStar.UInt32.v @x1)))))
                       ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 FStar.Int128.t)
                           ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                           (= @x7 @x6))
                          ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                          (Valid
                           ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                           (ApplyTT @x2 @x7)))
                         :qid @query.7)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4))))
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

; QUERY ID: (FStar.Int128.shift_left, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_85ff8c72007c6a09d02c51d19552f103 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(108,30-108,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named refinement_kinding_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(108,30-108,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(109,12-109,28); use=FStar.Int128.fsti(108,48-108,52)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 128)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x2)))
    :qid refinement_interpretation_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named refinement_interpretation_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
; haseq for Tm_refine_85ff8c72007c6a09d02c51d19552f103
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(108,30-108,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0))))
    :qid haseqTm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named haseqTm_refine_85ff8c72007c6a09d02c51d19552f103))
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t) (c: _: FStar.Int128.t{FStar.UInt32.v s < 128}).
;   (* - Could not prove post-condition *)
;   Prims.hasEq (FStar.Int.int_t 128) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.Int.int_t 128 ==>
;       FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int128.shift_arithmetic_right’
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
   ;; def=FStar.Int128.fsti(108,0-110,80); use=FStar.Int128.fsti(108,0-110,80)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Int128.t)
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(108,30-108,54)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(110,31-110,53)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(108,30-108,54)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(108,30-108,54)
         (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(108,30-108,54)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(108,30-108,54)
           (= @x3 (FStar.Int.int_t (BoxInt 128)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(108,30-108,54)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(108,30-108,54)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(110,60-110,72)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(108,30-108,54)
           (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Int128.shift_arithmetic_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.ones_vec (Term) Term)
(declare-fun FStar.BitVector.shift_arithmetic_right_vec (Term Term Term) Term)
(declare-fun FStar.Int.ones (Term) Term)
(declare-fun FStar.Int.shift_arithmetic_right (Term Term Term) Term)
(declare-fun FStar.UInt.ones (Term) Term)
; Equation for FStar.BitVector.ones_vec
;;; Fact-ids: Name FStar.BitVector.ones_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(42,4-42,12); use=FStar.BitVector.fsti(42,4-42,12)
  (forall ((@x0 Term))
   (! (= (FStar.BitVector.ones_vec @x0) (FStar.Seq.Base.create U_zero Prims.bool @x0 (BoxBool true)))
    :pattern ((FStar.BitVector.ones_vec @x0))
    :qid equation_FStar.BitVector.ones_vec))
  :named equation_FStar.BitVector.ones_vec))
; Equation for FStar.BitVector.shift_arithmetic_right_vec
;;; Fact-ids: Name FStar.BitVector.shift_arithmetic_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(161,4-161,30); use=FStar.BitVector.fsti(161,4-161,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2)
     (let ((@lb3 (FStar.Seq.Base.index U_zero Prims.bool @x1 (BoxInt 0))))
      (ite
       (= @lb3 (BoxBool true))
       (let ((@lb4 (Prims.op_GreaterThanOrEqual @x2 @x0)))
        (ite
         (= @lb4 (BoxBool true))
         (FStar.BitVector.ones_vec @x0)
         (let ((@lb5 (Prims.op_Equality Prims.int @x2 (BoxInt 0))))
          (ite
           (= @lb5 (BoxBool true))
           @x1
           (FStar.Seq.Base.append
            U_zero
            Prims.bool
            (FStar.BitVector.ones_vec @x2)
            (FStar.Seq.Base.slice U_zero Prims.bool @x1 (BoxInt 0) (Prims.op_Subtraction @x0 @x2)))))))
       (FStar.BitVector.shift_right_vec @x0 @x1 @x2))))
    :pattern ((FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.shift_arithmetic_right_vec))
  :named equation_FStar.BitVector.shift_arithmetic_right_vec))
; Equation for FStar.Int.ones
;;; Fact-ids: Name FStar.Int.ones; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(77,4-77,8); use=FStar.Int.fsti(77,4-77,8)
  (forall ((@x0 Term))
   (! (= (FStar.Int.ones @x0) (BoxInt -1))
    :pattern ((FStar.Int.ones @x0))
    :qid equation_FStar.Int.ones))
  :named equation_FStar.Int.ones))
; Equation for FStar.Int.shift_arithmetic_right
;;; Fact-ids: Name FStar.Int.shift_arithmetic_right; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(370,4-370,26); use=FStar.Int.fsti(370,4-370,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.shift_arithmetic_right @x0 @x1 @x2)
     (FStar.Int.from_vec
      @x0
      (FStar.BitVector.shift_arithmetic_right_vec @x0 (FStar.Int.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.Int.shift_arithmetic_right @x0 @x1 @x2))
    :qid equation_FStar.Int.shift_arithmetic_right))
  :named equation_FStar.Int.shift_arithmetic_right))
; Equation for FStar.UInt.ones
;;; Fact-ids: Name FStar.UInt.ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(64,4-64,8); use=FStar.UInt.fsti(64,4-64,8)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.ones @x0) (FStar.UInt.max_int @x0))
    :pattern ((FStar.UInt.ones @x0))
    :qid equation_FStar.UInt.ones))
  :named equation_FStar.UInt.ones))
; Lemma: FStar.BitVector.shift_arithmetic_right_vec_lemma_1
;;; Fact-ids: Name FStar.BitVector.shift_arithmetic_right_vec_lemma_1; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x2)))
     ;; def=FStar.BitVector.fsti(169,21-169,76); use=FStar.BitVector.fsti(169,21-169,76)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2)
       @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (BoxInt 0))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.shift_arithmetic_right_vec_lemma_1))
  :named lemma_FStar.BitVector.shift_arithmetic_right_vec_lemma_1))
; Lemma: FStar.BitVector.shift_arithmetic_right_vec_lemma_2
;;; Fact-ids: Name FStar.BitVector.shift_arithmetic_right_vec_lemma_2; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x2)))
     ;; def=FStar.BitVector.fsti(174,21-174,82); use=FStar.BitVector.fsti(174,21-174,82)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2)
       @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Subtraction @x3 @x2))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.shift_arithmetic_right_vec_lemma_2))
  :named lemma_FStar.BitVector.shift_arithmetic_right_vec_lemma_2))
; Lemma: FStar.Int.ones_from_vec_lemma
;;; Fact-ids: Name FStar.Int.ones_from_vec_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.Int.fsti(235,33-235,64); use=FStar.Int.fsti(235,33-235,64)
     (= (FStar.Int.from_vec @x0 (FStar.BitVector.ones_vec @x0)) (FStar.Int.ones @x0)))
    :pattern ((FStar.Int.from_vec @x0 (FStar.BitVector.ones_vec @x0)))
    :qid lemma_FStar.Int.ones_from_vec_lemma))
  :named lemma_FStar.Int.ones_from_vec_lemma))
; Lemma: FStar.Int.ones_to_vec_lemma
;;; Fact-ids: Name FStar.Int.ones_to_vec_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.Int.fsti(231,17-231,66); use=FStar.Int.fsti(231,17-231,66)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.Int.to_vec @x0 (FStar.Int.ones @x0)) @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.ones_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.Int.to_vec @x0 (FStar.Int.ones @x0)) @x1))
    :qid lemma_FStar.Int.ones_to_vec_lemma))
  :named lemma_FStar.Int.ones_to_vec_lemma))
; Lemma: FStar.UInt.ones_from_vec_lemma
;;; Fact-ids: Name FStar.UInt.ones_from_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     ;; def=FStar.UInt.fsti(265,33-265,64); use=FStar.UInt.fsti(265,33-265,64)
     (=
      (FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.ones_vec @x0))
      (FStar.UInt.ones @x0)))
    :pattern ((FStar.UInt.from_vec.fuel_instrumented ZFuel @x0 (FStar.BitVector.ones_vec @x0)))
    :qid lemma_FStar.UInt.ones_from_vec_lemma))
  :named lemma_FStar.UInt.ones_from_vec_lemma))
; Lemma: FStar.UInt.ones_to_vec_lemma
;;; Fact-ids: Name FStar.UInt.ones_to_vec_lemma; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.UInt.fsti(261,17-261,66); use=FStar.UInt.fsti(261,17-261,66)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.ones @x0))
       @x1)
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.ones_vec @x0) @x1)))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.UInt.to_vec.fuel_instrumented ZFuel @x0 (FStar.UInt.ones @x0))
       @x1))
    :qid lemma_FStar.UInt.ones_to_vec_lemma))
  :named lemma_FStar.UInt.ones_to_vec_lemma))
; free var typing
;;; Fact-ids: Name FStar.BitVector.ones_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(42,4-42,12); use=FStar.BitVector.fsti(42,4-42,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.pos)
     (HasType (FStar.BitVector.ones_vec @x0) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.ones_vec @x0))
    :qid typing_FStar.BitVector.ones_vec))
  :named typing_FStar.BitVector.ones_vec))
; free var typing
;;; Fact-ids: Name FStar.BitVector.shift_arithmetic_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(161,4-161,30); use=FStar.BitVector.fsti(161,4-161,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.shift_arithmetic_right_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.shift_arithmetic_right_vec))
  :named typing_FStar.BitVector.shift_arithmetic_right_vec))
; free var typing
;;; Fact-ids: Name FStar.Int.ones; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(77,4-77,8); use=FStar.Int.fsti(77,4-77,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.ones @x0) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.ones @x0))
    :qid typing_FStar.Int.ones))
  :named typing_FStar.Int.ones))
; free var typing
;;; Fact-ids: Name FStar.Int.shift_arithmetic_right; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(370,4-370,26); use=FStar.Int.fsti(370,4-370,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.Int.shift_arithmetic_right @x0 @x1 @x2) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.shift_arithmetic_right @x0 @x1 @x2))
    :qid typing_FStar.Int.shift_arithmetic_right))
  :named typing_FStar.Int.shift_arithmetic_right))
; free var typing
;;; Fact-ids: Name FStar.UInt.ones; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(64,4-64,8); use=FStar.UInt.fsti(64,4-64,8)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.ones @x0) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.ones @x0))
    :qid typing_FStar.UInt.ones))
  :named typing_FStar.UInt.ones))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.Int128.t).
;     FStar.UInt32.v s < 128 /\
;     (forall (pure_result: FStar.Int128.t).
;         FStar.Int.shift_arithmetic_right (FStar.Int128.v a) (FStar.UInt32.v s) =
;         FStar.Int128.v pure_result ==>
;         p pure_result) ==>
;     (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;     (forall (return_val: Prims.nat).
;         return_val == FStar.UInt32.v s ==>
;         (forall (any_result: FStar.Int.int_t 128).
;             FStar.Int.shift_arithmetic_right (FStar.Int128.v a) (FStar.UInt32.v s) == any_result ==>
;             (forall (any_result: FStar.Int128.t).
;                 any_result ==
;                 FStar.Int128.Mk
;                 (FStar.Int.shift_arithmetic_right (FStar.Int128.v a) (FStar.UInt32.v s)) ==>
;                 (forall (return_val: FStar.Int128.t). return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let shift_arithmetic_right’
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.Int128.t) (HasType @x1 (FStar.UInt32.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.Int128.t))
          ;; def=FStar.Int128.fsti(109,12-109,28); use=FStar.Int128.fst(70,33-70,79)
          (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 128)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fst(70,33-70,79)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.Int128.t))
              ;; def=FStar.Int128.fsti(110,21-110,78); use=FStar.Int128.fst(70,33-70,79)
              (or
               label_2
               ;; def=FStar.Int128.fsti(110,21-110,78); use=FStar.Int128.fst(70,33-70,79)
               (=
                (FStar.Int.shift_arithmetic_right
                 (BoxInt 128)
                 (FStar.Int128.v @x0)
                 (FStar.UInt32.v @x1))
                (FStar.Int128.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(70,33-70,79)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(70,33-70,79)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(70,33-70,79)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(70,33-70,79)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fst(70,33-70,79)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(70,66-70,78)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(70,66-70,78)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(70,66-70,78)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(70,66-70,78)
            (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fst(70,33-70,79)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fst(70,33-70,79)
              (= @x3 (FStar.UInt32.v @x1)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(70,33-70,79)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.Int.int_t (BoxInt 128)))
                 ;; def=FStar.Int128.fst(28,8-70,79); use=FStar.Int128.fst(70,33-70,79)
                 (=
                  (FStar.Int.shift_arithmetic_right
                   (BoxInt 128)
                   (FStar.Int128.v @x0)
                   (FStar.UInt32.v @x1))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(70,33-70,79)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.Int128.t)
                    ;; def=FStar.Int128.fst(70,33-70,79); use=FStar.Int128.fst(70,33-70,79)
                    (=
                     @x5
                     (FStar.Int128.Mk
                      (FStar.Int.shift_arithmetic_right
                       (BoxInt 128)
                       (FStar.Int128.v @x0)
                       (FStar.UInt32.v @x1)))))
                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 FStar.Int128.t)
                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                       (= @x6 @x5))
                      ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (ApplyTT @x2 @x6)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int128.shift_arithmetic_right, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_85ff8c72007c6a09d02c51d19552f103 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(117,20-117,44)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named refinement_kinding_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(117,20-117,44)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(118,12-118,28); use=FStar.Int128.fsti(117,38-117,42)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 128)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x2)))
    :qid refinement_interpretation_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named refinement_interpretation_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
; haseq for Tm_refine_85ff8c72007c6a09d02c51d19552f103
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(117,20-117,44)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0))))
    :qid haseqTm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named haseqTm_refine_85ff8c72007c6a09d02c51d19552f103))
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t) (c: _: FStar.Int128.t{FStar.UInt32.v s < 128}).
;   (* - Could not prove post-condition *)
;   Prims.hasEq (FStar.Int.int_t 128) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.Int.int_t 128 ==>
;       FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int128.rotate_right’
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
   ;; def=FStar.Int128.fsti(117,0-119,70); use=FStar.Int128.fsti(117,0-119,70)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Int128.t)
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(117,20-117,44)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(119,31-119,43)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(117,20-117,44)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(117,20-117,44)
         (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(117,20-117,44)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(117,20-117,44)
           (= @x3 (FStar.Int.int_t (BoxInt 128)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(117,20-117,44)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(117,20-117,44)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(119,50-119,62)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(117,20-117,44)
           (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Int128.rotate_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.rotate_right_vec (Term Term Term) Term)
(declare-fun FStar.Int.rotate_right (Term Term Term) Term)
; Equation for FStar.BitVector.rotate_right_vec
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(185,4-185,20); use=FStar.BitVector.fsti(185,4-185,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.rotate_right_vec @x0 @x1 @x2)
     (FStar.Seq.Base.append
      U_zero
      Prims.bool
      (FStar.Seq.Base.slice
       U_zero
       Prims.bool
       @x1
       (Prims.op_Subtraction @x0 (Prims.op_Modulus @x2 @x0))
       @x0)
      (FStar.Seq.Base.slice
       U_zero
       Prims.bool
       @x1
       (BoxInt 0)
       (Prims.op_Subtraction @x0 (Prims.op_Modulus @x2 @x0)))))
    :pattern ((FStar.BitVector.rotate_right_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.rotate_right_vec))
  :named equation_FStar.BitVector.rotate_right_vec))
; Equation for FStar.Int.rotate_right
;;; Fact-ids: Name FStar.Int.rotate_right; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(384,4-384,16); use=FStar.Int.fsti(384,4-384,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.rotate_right @x0 @x1 @x2)
     (FStar.Int.from_vec @x0 (FStar.BitVector.rotate_right_vec @x0 (FStar.Int.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.Int.rotate_right @x0 @x1 @x2))
    :qid equation_FStar.Int.rotate_right))
  :named equation_FStar.Int.rotate_right))
; Lemma: FStar.BitVector.rotate_right_vec_full_identity
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec_full_identity; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.BitVector.fsti(206,21-206,48); use=FStar.BitVector.fsti(206,21-206,48)
     (= (FStar.BitVector.rotate_right_vec @x0 @x1 @x0) @x1))
    :pattern ((FStar.BitVector.rotate_right_vec @x0 @x1 @x0))
    :qid lemma_FStar.BitVector.rotate_right_vec_full_identity))
  :named lemma_FStar.BitVector.rotate_right_vec_full_identity))
; Lemma: FStar.BitVector.rotate_right_vec_lemma
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec_lemma; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(196,21-196,88); use=FStar.BitVector.fsti(196,21-196,88)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_right_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       @x1
       (Prims.op_Modulus
        (Prims.op_Subtraction (Prims.op_Addition @x3 @x0) (Prims.op_Modulus @x2 @x0))
        @x0))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_right_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.rotate_right_vec_lemma))
  :named lemma_FStar.BitVector.rotate_right_vec_lemma))
; Lemma: FStar.Int.rotate_right_full_identity
;;; Fact-ids: Name FStar.Int.rotate_right_full_identity; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
     ;; def=FStar.Int.fsti(441,8-441,33); use=FStar.Int.fsti(441,8-441,33)
     (= (FStar.Int.rotate_right @x0 @x1 @x0) @x1))
    :pattern ((FStar.Int.rotate_right @x0 @x1 @x0))
    :qid lemma_FStar.Int.rotate_right_full_identity))
  :named lemma_FStar.Int.rotate_right_full_identity))
; free var typing
;;; Fact-ids: Name FStar.BitVector.rotate_right_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(185,4-185,20); use=FStar.BitVector.fsti(185,4-185,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.rotate_right_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.rotate_right_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.rotate_right_vec))
  :named typing_FStar.BitVector.rotate_right_vec))
; free var typing
;;; Fact-ids: Name FStar.Int.rotate_right; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(384,4-384,16); use=FStar.Int.fsti(384,4-384,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.Int.rotate_right @x0 @x1 @x2) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.rotate_right @x0 @x1 @x2))
    :qid typing_FStar.Int.rotate_right))
  :named typing_FStar.Int.rotate_right))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.Int128.t).
;     FStar.UInt32.v s < 128 /\
;     (forall (pure_result: FStar.Int128.t).
;         FStar.Int.rotate_right (FStar.Int128.v a) (FStar.UInt32.v s) = FStar.Int128.v pure_result ==>
;         p pure_result) ==>
;     (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;     (forall (return_val: Prims.nat).
;         return_val == FStar.UInt32.v s ==>
;         (forall (any_result: FStar.Int.int_t 128).
;             FStar.Int.rotate_right (FStar.Int128.v a) (FStar.UInt32.v s) == any_result ==>
;             (forall (any_result: FStar.Int128.t).
;                 any_result ==
;                 FStar.Int128.Mk (FStar.Int.rotate_right (FStar.Int128.v a) (FStar.UInt32.v s)) ==>
;                 (forall (return_val: FStar.Int128.t). return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_right’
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.Int128.t) (HasType @x1 (FStar.UInt32.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.Int128.t))
          ;; def=FStar.Int128.fsti(118,12-118,28); use=FStar.Int128.fst(72,23-72,59)
          (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 128)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fst(72,23-72,59)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.Int128.t))
              ;; def=FStar.Int128.fsti(119,21-119,68); use=FStar.Int128.fst(72,23-72,59)
              (or
               label_2
               ;; def=FStar.Int128.fsti(119,21-119,68); use=FStar.Int128.fst(72,23-72,59)
               (=
                (FStar.Int.rotate_right (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                (FStar.Int128.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(72,23-72,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(72,23-72,59)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(72,23-72,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(72,23-72,59)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fst(72,23-72,59)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(72,46-72,58)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(72,46-72,58)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(72,46-72,58)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(72,46-72,58)
            (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fst(72,23-72,59)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fst(72,23-72,59)
              (= @x3 (FStar.UInt32.v @x1)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(72,23-72,59)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.Int.int_t (BoxInt 128)))
                 ;; def=FStar.Int128.fst(28,8-72,59); use=FStar.Int128.fst(72,23-72,59)
                 (=
                  (FStar.Int.rotate_right (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(72,23-72,59)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.Int128.t)
                    ;; def=FStar.Int128.fst(72,23-72,59); use=FStar.Int128.fst(72,23-72,59)
                    (=
                     @x5
                     (FStar.Int128.Mk
                      (FStar.Int.rotate_right (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1)))))
                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 FStar.Int128.t)
                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                       (= @x6 @x5))
                      ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (ApplyTT @x2 @x6)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int128.rotate_right, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_85ff8c72007c6a09d02c51d19552f103 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(124,19-124,43)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named refinement_kinding_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(124,19-124,43)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(125,12-125,28); use=FStar.Int128.fsti(124,37-124,41)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x2)) (BoxInt_proj_0 (BoxInt 128)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x2)))
    :qid refinement_interpretation_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named refinement_interpretation_Tm_refine_85ff8c72007c6a09d02c51d19552f103))
; haseq for Tm_refine_85ff8c72007c6a09d02c51d19552f103
;;; Fact-ids: 
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=FStar.Int128.fsti(124,19-124,43)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x0))))
    :qid haseqTm_refine_85ff8c72007c6a09d02c51d19552f103))
  :named haseqTm_refine_85ff8c72007c6a09d02c51d19552f103))
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t) (c: _: FStar.Int128.t{FStar.UInt32.v s < 128}).
;   (* - Could not prove post-condition *)
;   Prims.hasEq (FStar.Int.int_t 128) /\
;   (forall (return_val: Prims.eqtype).
;       return_val == FStar.Int.int_t 128 ==>
;       FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Int128.rotate_left’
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
   ;; def=FStar.Int128.fsti(124,0-126,69); use=FStar.Int128.fsti(124,0-126,69)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 FStar.Int128.t)
       (HasType @x1 (FStar.UInt32.t Dummy_value))
       (HasType @x2 (Tm_refine_85ff8c72007c6a09d02c51d19552f103 @x1)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(124,19-124,43)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(126,31-126,42)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(124,19-124,43)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.Int128.fsti(124,19-124,43)
         (Prims.hasEq U_zero (FStar.Int.int_t (BoxInt 128)))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(124,19-124,43)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.eqtype)
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(124,19-124,43)
           (= @x3 (FStar.Int.int_t (BoxInt 128)))
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(124,19-124,43)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(124,19-124,43)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32))))
          ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(126,49-126,61)
          (or
           label_2
           ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fsti(124,19-124,43)
           (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.Int128.rotate_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.rotate_left_vec (Term Term Term) Term)
(declare-fun FStar.Int.rotate_left (Term Term Term) Term)
; Equation for FStar.BitVector.rotate_left_vec
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(180,4-180,19); use=FStar.BitVector.fsti(180,4-180,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.rotate_left_vec @x0 @x1 @x2)
     (FStar.Seq.Base.append
      U_zero
      Prims.bool
      (FStar.Seq.Base.slice U_zero Prims.bool @x1 (Prims.op_Modulus @x2 @x0) @x0)
      (FStar.Seq.Base.slice U_zero Prims.bool @x1 (BoxInt 0) (Prims.op_Modulus @x2 @x0))))
    :pattern ((FStar.BitVector.rotate_left_vec @x0 @x1 @x2))
    :qid equation_FStar.BitVector.rotate_left_vec))
  :named equation_FStar.BitVector.rotate_left_vec))
; Equation for FStar.Int.rotate_left
;;; Fact-ids: Name FStar.Int.rotate_left; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(378,4-378,15); use=FStar.Int.fsti(378,4-378,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.rotate_left @x0 @x1 @x2)
     (FStar.Int.from_vec @x0 (FStar.BitVector.rotate_left_vec @x0 (FStar.Int.to_vec @x0 @x1) @x2)))
    :pattern ((FStar.Int.rotate_left @x0 @x1 @x2))
    :qid equation_FStar.Int.rotate_left))
  :named equation_FStar.Int.rotate_left))
; Lemma: FStar.BitVector.rotate_left_vec_full_identity
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec_full_identity; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     ;; def=FStar.BitVector.fsti(201,21-201,47); use=FStar.BitVector.fsti(201,21-201,47)
     (= (FStar.BitVector.rotate_left_vec @x0 @x1 @x0) @x1))
    :pattern ((FStar.BitVector.rotate_left_vec @x0 @x1 @x0))
    :qid lemma_FStar.BitVector.rotate_left_vec_full_identity))
  :named lemma_FStar.BitVector.rotate_left_vec_full_identity))
; Lemma: FStar.BitVector.rotate_left_vec_lemma
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec_lemma; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(191,21-191,77); use=FStar.BitVector.fsti(191,21-191,77)
     (=
      (FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_left_vec @x0 @x1 @x2) @x3)
      (FStar.Seq.Base.index U_zero Prims.bool @x1 (Prims.op_Modulus (Prims.op_Addition @x3 @x2) @x0))))
    :pattern
     ((FStar.Seq.Base.index U_zero Prims.bool (FStar.BitVector.rotate_left_vec @x0 @x1 @x2) @x3))
    :qid lemma_FStar.BitVector.rotate_left_vec_lemma))
  :named lemma_FStar.BitVector.rotate_left_vec_lemma))
; Lemma: FStar.Int.rotate_left_full_identity
;;; Fact-ids: Name FStar.Int.rotate_left_full_identity; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
     ;; def=FStar.Int.fsti(436,8-436,32); use=FStar.Int.fsti(436,8-436,32)
     (= (FStar.Int.rotate_left @x0 @x1 @x0) @x1))
    :pattern ((FStar.Int.rotate_left @x0 @x1 @x0))
    :qid lemma_FStar.Int.rotate_left_full_identity))
  :named lemma_FStar.Int.rotate_left_full_identity))
; free var typing
;;; Fact-ids: Name FStar.BitVector.rotate_left_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(180,4-180,19); use=FStar.BitVector.fsti(180,4-180,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.BitVector.rotate_left_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.rotate_left_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.rotate_left_vec))
  :named typing_FStar.BitVector.rotate_left_vec))
; free var typing
;;; Fact-ids: Name FStar.Int.rotate_left; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(378,4-378,15); use=FStar.Int.fsti(378,4-378,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)) (HasType @x2 Prims.nat))
     (HasType (FStar.Int.rotate_left @x0 @x1 @x2) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.rotate_left @x0 @x1 @x2))
    :qid typing_FStar.Int.rotate_left))
  :named typing_FStar.Int.rotate_left))
(push) ;; push{1
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: FStar.Int128.t) (s: FStar.UInt32.t).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post FStar.Int128.t).
;     FStar.UInt32.v s < 128 /\
;     (forall (pure_result: FStar.Int128.t).
;         FStar.Int.rotate_left (FStar.Int128.v a) (FStar.UInt32.v s) = FStar.Int128.v pure_result ==>
;         p pure_result) ==>
;     (FStar.UInt.size (FStar.UInt32.v s) 32 ==> FStar.UInt32.v s >= 0) /\
;     (forall (return_val: Prims.nat).
;         return_val == FStar.UInt32.v s ==>
;         (forall (any_result: FStar.Int.int_t 128).
;             FStar.Int.rotate_left (FStar.Int128.v a) (FStar.UInt32.v s) == any_result ==>
;             (forall (any_result: FStar.Int128.t).
;                 any_result ==
;                 FStar.Int128.Mk (FStar.Int.rotate_left (FStar.Int128.v a) (FStar.UInt32.v s)) ==>
;                 (forall (return_val: FStar.Int128.t). return_val == any_result ==> p return_val))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_left’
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
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 FStar.Int128.t) (HasType @x1 (FStar.UInt32.t Dummy_value)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero FStar.Int128.t))
          ;; def=FStar.Int128.fsti(125,12-125,28); use=FStar.Int128.fst(74,22-74,57)
          (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 128)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fst(74,22-74,57)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 FStar.Int128.t))
              ;; def=FStar.Int128.fsti(126,21-126,67); use=FStar.Int128.fst(74,22-74,57)
              (or
               label_2
               ;; def=FStar.Int128.fsti(126,21-126,67); use=FStar.Int128.fst(74,22-74,57)
               (=
                (FStar.Int.rotate_left (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                (FStar.Int128.v @x3))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(74,22-74,57)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(74,22-74,57)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(74,22-74,57)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fst(74,22-74,57)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fst(74,22-74,57)
         (and
          (implies
           ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(74,44-74,56)
           (Valid
            ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fst(74,44-74,56)
            (FStar.UInt.size (FStar.UInt32.v @x1) (BoxInt 32)))
           ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(74,44-74,56)
           (or
            label_3
            ;; def=Prims.fst(642,18-642,24); use=FStar.Int128.fst(74,44-74,56)
            (>= (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 0)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fst(74,22-74,57)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.nat)
              ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fst(74,22-74,57)
              (= @x3 (FStar.UInt32.v @x1)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(74,22-74,57)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (FStar.Int.int_t (BoxInt 128)))
                 ;; def=FStar.Int128.fst(28,8-74,57); use=FStar.Int128.fst(74,22-74,57)
                 (=
                  (FStar.Int.rotate_left (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))
                  @x4))
                ;; def=Prims.fst(419,66-419,102); use=FStar.Int128.fst(74,22-74,57)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 FStar.Int128.t)
                    ;; def=FStar.Int128.fst(74,22-74,57); use=FStar.Int128.fst(74,22-74,57)
                    (=
                     @x5
                     (FStar.Int128.Mk
                      (FStar.Int.rotate_left (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1)))))
                   ;; def=Prims.fst(322,2-322,58); use=Prims.fst(394,19-394,31)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 FStar.Int128.t)
                       ;; def=Prims.fst(322,26-322,41); use=Prims.fst(394,19-394,31)
                       (= @x6 @x5))
                      ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                      (Valid
                       ;; def=Prims.fst(322,46-322,58); use=Prims.fst(394,19-394,31)
                       (ApplyTT @x2 @x6)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int128.rotate_left, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.BitVector.lognot_vec (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.lognot_vec.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.BitVector.logxor_vec (Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.BitVector.logxor_vec.fuel_instrumented (Fuel Term Term Term) Term)
(declare-fun FStar.Int.lognot (Term Term) Term)
(declare-fun FStar.Int.logxor (Term Term Term) Term)
(declare-fun FStar.Int.nth (Term Term Term) Term)
(declare-fun FStar.Int.sub (Term Term Term) Term)
(declare-fun FStar.Int128.logxor (Term Term) Term)
(declare-fun FStar.Int128.shift_arithmetic_right (Term Term) Term)
(declare-fun FStar.Int128.sub (Term Term) Term)
(declare-fun FStar.UInt.lognot (Term Term) Term)
(declare-fun FStar.UInt.sub_mod (Term Term Term) Term)
(declare-fun Prims.abs (Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 (Term Term) Term)
(declare-fun Tm_refine_30b9049cb2adda82039acaac6c2ffa12 (Term Term) Term)
(declare-fun Tm_refine_659e55e38139824ea2eb3ddc3c5a545a (Term Term) Term)
(declare-fun Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.BitVector.lognot_vec @x0 @x1)
     (FStar.BitVector.lognot_vec.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.logxor_vec @x0 @x1 @x2)
     (FStar.BitVector.logxor_vec.fuel_instrumented MaxFuel @x0 @x1 @x2))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.lognot_vec.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
     (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x1 @x2 @x3))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named @fuel_irrelevance_FStar.BitVector.logxor_vec.fuel_instrumented))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.Int.lognot
;;; Fact-ids: Name FStar.Int.lognot; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(271,4-271,10); use=FStar.Int.fsti(271,4-271,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.lognot @x0 @x1)
     (FStar.Int.from_vec @x0 (FStar.BitVector.lognot_vec @x0 (FStar.Int.to_vec @x0 @x1))))
    :pattern ((FStar.Int.lognot @x0 @x1))
    :qid equation_FStar.Int.lognot))
  :named equation_FStar.Int.lognot))
; Equation for FStar.Int.logxor
;;; Fact-ids: Name FStar.Int.logxor; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(265,4-265,10); use=FStar.Int.fsti(265,4-265,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.logxor @x0 @x1 @x2)
     (FStar.Int.from_vec
      @x0
      (FStar.BitVector.logxor_vec @x0 (FStar.Int.to_vec @x0 @x1) (FStar.Int.to_vec @x0 @x2))))
    :pattern ((FStar.Int.logxor @x0 @x1 @x2))
    :qid equation_FStar.Int.logxor))
  :named equation_FStar.Int.logxor))
; Equation for FStar.Int.nth
;;; Fact-ids: Name FStar.Int.nth; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(240,4-240,7); use=FStar.Int.fsti(240,4-240,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Int.nth @x0 @x1 @x2)
     (FStar.Seq.Base.index U_zero Prims.bool (FStar.Int.to_vec @x0 @x1) @x2))
    :pattern ((FStar.Int.nth @x0 @x1 @x2))
    :qid equation_FStar.Int.nth))
  :named equation_FStar.Int.nth))
; Equation for FStar.Int.sub
;;; Fact-ids: Name FStar.Int.sub; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(109,4-109,7); use=FStar.Int.fsti(109,4-109,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (FStar.Int.sub @x0 @x1 @x2) (Prims.op_Subtraction @x1 @x2))
    :pattern ((FStar.Int.sub @x0 @x1 @x2))
    :qid equation_FStar.Int.sub))
  :named equation_FStar.Int.sub))
; Equation for FStar.Int128.logxor
;;; Fact-ids: Name FStar.Int128.logxor; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(60,4-60,10); use=FStar.Int128.fst(60,4-60,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int128.logxor @x0 @x1)
     (FStar.Int128.Mk (FStar.Int.logxor (BoxInt 128) (FStar.Int128.v @x0) (FStar.Int128.v @x1))))
    :pattern ((FStar.Int128.logxor @x0 @x1))
    :qid equation_FStar.Int128.logxor))
  :named equation_FStar.Int128.logxor))
; Equation for FStar.Int128.shift_arithmetic_right
;;; Fact-ids: Name FStar.Int128.shift_arithmetic_right; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(70,4-70,26); use=FStar.Int128.fst(70,4-70,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int128.shift_arithmetic_right @x0 @x1)
     (FStar.Int128.Mk
      (FStar.Int.shift_arithmetic_right (BoxInt 128) (FStar.Int128.v @x0) (FStar.UInt32.v @x1))))
    :pattern ((FStar.Int128.shift_arithmetic_right @x0 @x1))
    :qid equation_FStar.Int128.shift_arithmetic_right))
  :named equation_FStar.Int128.shift_arithmetic_right))
; Equation for FStar.Int128.sub
;;; Fact-ids: Name FStar.Int128.sub; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(50,4-50,7); use=FStar.Int128.fst(50,4-50,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int128.sub @x0 @x1)
     (FStar.Int128.Mk (FStar.Int.sub (BoxInt 128) (FStar.Int128.v @x0) (FStar.Int128.v @x1))))
    :pattern ((FStar.Int128.sub @x0 @x1))
    :qid equation_FStar.Int128.sub))
  :named equation_FStar.Int128.sub))
; Equation for FStar.UInt.lognot
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.lognot @x0 @x1)
     (FStar.UInt.from_vec @x0 (FStar.BitVector.lognot_vec @x0 (FStar.UInt.to_vec @x0 @x1))))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid equation_FStar.UInt.lognot))
  :named equation_FStar.UInt.lognot))
; Equation for FStar.UInt.sub_mod
;;; Fact-ids: Name FStar.UInt.sub_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(112,4-112,11); use=FStar.UInt.fsti(112,4-112,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.sub_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Subtraction @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.sub_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.sub_mod))
  :named equation_FStar.UInt.sub_mod))
; Equation for Prims.abs
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (=
     (Prims.abs @x0)
     (let ((@lb1 (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
      (ite (= @lb1 (BoxBool true)) @x0 (Prims.op_Minus @x0))))
    :pattern ((Prims.abs @x0))
    :qid equation_Prims.abs))
  :named equation_Prims.abs))
; Equation for fuel-instrumented recursive function: FStar.BitVector.lognot_vec
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb3 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))))
         (FStar.BitVector.lognot_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.lognot_vec.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.BitVector.logxor_vec
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (=
      (FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3)
      (let ((@lb4 (Prims.op_Equality Prims.int @x1 (BoxInt 1))))
       (ite
        (= @lb4 (BoxBool true))
        (FStar.Seq.Base.create
         U_zero
         Prims.bool
         (BoxInt 1)
         (Prims.op_disEquality
          Prims.bool
          (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
          (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
        (FStar.Seq.Base.append
         U_zero
         Prims.bool
         (FStar.Seq.Base.create
          U_zero
          Prims.bool
          (BoxInt 1)
          (Prims.op_disEquality
           Prims.bool
           (FStar.Seq.Base.index U_zero Prims.bool @x2 (BoxInt 0))
           (FStar.Seq.Base.index U_zero Prims.bool @x3 (BoxInt 0))))
         (FStar.BitVector.logxor_vec.fuel_instrumented
          @u0
          (Prims.op_Subtraction @x1 (BoxInt 1))
          (FStar.Seq.Base.slice U_zero Prims.bool @x2 (BoxInt 1) @x1)
          (FStar.Seq.Base.slice U_zero Prims.bool @x3 (BoxInt 1) @x1)))))))
    :weight 0
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented (SFuel @u0) @x1 @x2 @x3))
    :qid equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named equation_with_fuel_FStar.BitVector.logxor_vec.fuel_instrumented))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; haseq for Tm_refine_2190e73f08edb5e961ea99644a5f6aa6
;;; Fact-ids: Name FStar.Int128.logxor; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(84,30-84,31); use=FStar.Int128.fst(60,4-60,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 @x0 @x1)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 @x0 @x1))))
    :qid haseqTm_refine_2190e73f08edb5e961ea99644a5f6aa6))
  :named haseqTm_refine_2190e73f08edb5e961ea99644a5f6aa6))
; haseq for Tm_refine_30b9049cb2adda82039acaac6c2ffa12
;;; Fact-ids: Name FStar.Int128.shift_arithmetic_right; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(108,53-108,54); use=FStar.Int128.fst(70,4-70,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_30b9049cb2adda82039acaac6c2ffa12 @x0 @x1)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_30b9049cb2adda82039acaac6c2ffa12 @x0 @x1))))
    :qid haseqTm_refine_30b9049cb2adda82039acaac6c2ffa12))
  :named haseqTm_refine_30b9049cb2adda82039acaac6c2ffa12))
; haseq for Tm_refine_659e55e38139824ea2eb3ddc3c5a545a
;;; Fact-ids: Name FStar.Int128.sub; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(58,27-58,28); use=FStar.Int128.fst(50,4-50,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_659e55e38139824ea2eb3ddc3c5a545a @x0 @x1)))
     (Valid (Prims.hasEq U_zero FStar.Int128.t)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_659e55e38139824ea2eb3ddc3c5a545a @x0 @x1))))
    :qid haseqTm_refine_659e55e38139824ea2eb3ddc3c5a545a))
  :named haseqTm_refine_659e55e38139824ea2eb3ddc3c5a545a))
; haseq for Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4
;;; Fact-ids: Name FStar.Int.incr; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(81,11-81,20); use=FStar.Int.fsti(81,11-81,20)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 @x0))))
    :qid haseqTm_refine_dcbbaccec0a9dbd3681a14f97d5258f4))
  :named haseqTm_refine_dcbbaccec0a9dbd3681a14f97d5258f4))
; Lemma: FStar.BitVector.lognot_vec_definition
;;; Fact-ids: Name FStar.BitVector.lognot_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(85,21-85,64); use=FStar.BitVector.fsti(85,21-85,64)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2)
      (Prims.op_Negation (FStar.Seq.Base.index U_zero Prims.bool @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.lognot_vec.fuel_instrumented ZFuel @x0 @x1)
       @x2))
    :qid lemma_FStar.BitVector.lognot_vec_definition))
  :named lemma_FStar.BitVector.lognot_vec_definition))
; Lemma: FStar.BitVector.logxor_vec_definition
;;; Fact-ids: Name FStar.BitVector.logxor_vec_definition; Namespace FStar.BitVector
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.BitVector.fsti(63,21-63,75); use=FStar.BitVector.fsti(63,21-63,75)
     (=
      (FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3)
      (Prims.op_disEquality
       Prims.bool
       (FStar.Seq.Base.index U_zero Prims.bool @x1 @x3)
       (FStar.Seq.Base.index U_zero Prims.bool @x2 @x3))))
    :pattern
     ((FStar.Seq.Base.index
       U_zero
       Prims.bool
       (FStar.BitVector.logxor_vec.fuel_instrumented ZFuel @x0 @x1 @x2)
       @x3))
    :qid lemma_FStar.BitVector.logxor_vec_definition))
  :named lemma_FStar.BitVector.logxor_vec_definition))
; Lemma: FStar.Int.lognot_definition
;;; Fact-ids: Name FStar.Int.lognot_definition; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.Int.fsti(292,10-292,43); use=FStar.Int.fsti(292,10-292,43)
     (=
      (FStar.Int.nth @x0 (FStar.Int.lognot @x0 @x1) @x2)
      (Prims.op_Negation (FStar.Int.nth @x0 @x1 @x2))))
    :pattern ((FStar.Int.nth @x0 (FStar.Int.lognot @x0 @x1) @x2))
    :qid lemma_FStar.Int.lognot_definition))
  :named lemma_FStar.Int.lognot_definition))
; Lemma: FStar.Int.logxor_definition
;;; Fact-ids: Name FStar.Int.logxor_definition; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (FStar.Int.int_t @x0))
      (HasType @x3 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.Int.fsti(282,10-282,53); use=FStar.Int.fsti(282,10-282,53)
     (=
      (FStar.Int.nth @x0 (FStar.Int.logxor @x0 @x1 @x2) @x3)
      (Prims.op_disEquality Prims.bool (FStar.Int.nth @x0 @x1 @x3) (FStar.Int.nth @x0 @x2 @x3))))
    :pattern ((FStar.Int.nth @x0 (FStar.Int.logxor @x0 @x1 @x2) @x3))
    :qid lemma_FStar.Int.logxor_definition))
  :named lemma_FStar.Int.logxor_definition))
; Lemma: FStar.Int.ones_nth_lemma
;;; Fact-ids: Name FStar.Int.ones_nth_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.Int.fsti(258,33-258,56); use=FStar.Int.fsti(258,33-258,56)
     (= (FStar.Int.nth @x0 (FStar.Int.ones @x0) @x1) (BoxBool true)))
    :pattern ((FStar.Int.nth @x0 (FStar.Int.ones @x0) @x1))
    :qid lemma_FStar.Int.ones_nth_lemma))
  :named lemma_FStar.Int.ones_nth_lemma))
; Lemma: FStar.Int.shift_arithmetic_right_lemma_1
;;; Fact-ids: Name FStar.Int.shift_arithmetic_right_lemma_1; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_34425c23b534b8a294f8f063dd9faa4b @x0 @x2)))
     ;; def=FStar.Int.fsti(415,10-415,59); use=FStar.Int.fsti(415,10-415,59)
     (=
      (FStar.Int.nth @x0 (FStar.Int.shift_arithmetic_right @x0 @x1 @x2) @x3)
      (FStar.Int.nth @x0 @x1 (BoxInt 0))))
    :pattern ((FStar.Int.nth @x0 (FStar.Int.shift_arithmetic_right @x0 @x1 @x2) @x3))
    :qid lemma_FStar.Int.shift_arithmetic_right_lemma_1))
  :named lemma_FStar.Int.shift_arithmetic_right_lemma_1))
; Lemma: FStar.Int.shift_arithmetic_right_lemma_2
;;; Fact-ids: Name FStar.Int.shift_arithmetic_right_lemma_2; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 Prims.nat)
      (HasType @x3 (Tm_refine_c0ec47abc53a2509e744dad22ccf8191 @x0 @x2)))
     ;; def=FStar.Int.fsti(420,17-420,75); use=FStar.Int.fsti(420,17-420,75)
     (=
      (FStar.Int.nth @x0 (FStar.Int.shift_arithmetic_right @x0 @x1 @x2) @x3)
      (FStar.Int.nth @x0 @x1 (Prims.op_Subtraction @x3 @x2))))
    :pattern ((FStar.Int.nth @x0 (FStar.Int.shift_arithmetic_right @x0 @x1 @x2) @x3))
    :qid lemma_FStar.Int.shift_arithmetic_right_lemma_2))
  :named lemma_FStar.Int.shift_arithmetic_right_lemma_2))
; Lemma: FStar.Int.zero_nth_lemma
;;; Fact-ids: Name FStar.Int.zero_nth_lemma; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     ;; def=FStar.Int.fsti(248,33-248,55); use=FStar.Int.fsti(248,33-248,55)
     (= (FStar.Int.nth @x0 (FStar.Int.zero @x0) @x1) (BoxBool false)))
    :pattern ((FStar.Int.nth @x0 (FStar.Int.zero @x0) @x1))
    :qid lemma_FStar.Int.zero_nth_lemma))
  :named lemma_FStar.Int.zero_nth_lemma))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int128.logxor; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(84,30-84,31); use=FStar.Int128.fst(60,4-60,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(86,21-86,44); use=FStar.Int128.fst(60,4-60,10)
      (=
       (FStar.Int.logxor (BoxInt 128) (FStar.Int128.v @x2) (FStar.Int128.v @x3))
       (FStar.Int128.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2190e73f08edb5e961ea99644a5f6aa6))
  :named refinement_interpretation_Tm_refine_2190e73f08edb5e961ea99644a5f6aa6))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int128.shift_arithmetic_right; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(108,53-108,54); use=FStar.Int128.fst(70,4-70,26)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_30b9049cb2adda82039acaac6c2ffa12 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(110,21-110,78); use=FStar.Int128.fst(70,4-70,26)
      (=
       (FStar.Int.shift_arithmetic_right (BoxInt 128) (FStar.Int128.v @x2) (FStar.UInt32.v @x3))
       (FStar.Int128.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_30b9049cb2adda82039acaac6c2ffa12 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_30b9049cb2adda82039acaac6c2ffa12))
  :named refinement_interpretation_Tm_refine_30b9049cb2adda82039acaac6c2ffa12))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int128.sub; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(58,27-58,28); use=FStar.Int128.fst(50,4-50,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_659e55e38139824ea2eb3ddc3c5a545a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(60,21-60,36); use=FStar.Int128.fst(50,4-50,7)
      (= (Prims.op_Subtraction (FStar.Int128.v @x2) (FStar.Int128.v @x3)) (FStar.Int128.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_659e55e38139824ea2eb3ddc3c5a545a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_659e55e38139824ea2eb3ddc3c5a545a))
  :named refinement_interpretation_Tm_refine_659e55e38139824ea2eb3ddc3c5a545a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.incr; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(81,11-81,20); use=FStar.Int.fsti(81,11-81,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 @x2))
     (HasTypeFuel @u0 @x1 (FStar.Int.int_t @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 @x2)))
    :qid refinement_interpretation_Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4))
  :named refinement_interpretation_Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4))
; refinement kinding
;;; Fact-ids: Name FStar.Int128.logxor; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(84,30-84,31); use=FStar.Int128.fst(60,4-60,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2190e73f08edb5e961ea99644a5f6aa6))
  :named refinement_kinding_Tm_refine_2190e73f08edb5e961ea99644a5f6aa6))
; refinement kinding
;;; Fact-ids: Name FStar.Int128.shift_arithmetic_right; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(108,53-108,54); use=FStar.Int128.fst(70,4-70,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_30b9049cb2adda82039acaac6c2ffa12 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_30b9049cb2adda82039acaac6c2ffa12 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_30b9049cb2adda82039acaac6c2ffa12))
  :named refinement_kinding_Tm_refine_30b9049cb2adda82039acaac6c2ffa12))
; refinement kinding
;;; Fact-ids: Name FStar.Int128.sub; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(58,27-58,28); use=FStar.Int128.fst(50,4-50,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_659e55e38139824ea2eb3ddc3c5a545a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_659e55e38139824ea2eb3ddc3c5a545a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_659e55e38139824ea2eb3ddc3c5a545a))
  :named refinement_kinding_Tm_refine_659e55e38139824ea2eb3ddc3c5a545a))
; refinement kinding
;;; Fact-ids: Name FStar.Int.incr; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(81,11-81,20); use=FStar.Int.fsti(81,11-81,20)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4))
  :named refinement_kinding_Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 Prims.pos) (HasType @x2 (FStar.BitVector.bv_t @x1)))
     (HasType (FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2) (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.lognot_vec.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.lognot_vec.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 Prims.pos)
      (HasType @x2 (FStar.BitVector.bv_t @x1))
      (HasType @x3 (FStar.BitVector.bv_t @x1)))
     (HasType
      (FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3)
      (FStar.BitVector.bv_t @x1)))
    :pattern ((FStar.BitVector.logxor_vec.fuel_instrumented @u0 @x1 @x2 @x3))
    :qid token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
  :named token_correspondence_FStar.BitVector.logxor_vec.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.BitVector.lognot_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(78,8-78,18); use=FStar.BitVector.fsti(78,8-78,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.lognot_vec @x0 @x1) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.lognot_vec @x0 @x1))
    :qid typing_FStar.BitVector.lognot_vec))
  :named typing_FStar.BitVector.lognot_vec))
; free var typing
;;; Fact-ids: Name FStar.BitVector.logxor_vec; Namespace FStar.BitVector
(assert
 (! ;; def=FStar.BitVector.fsti(56,8-56,18); use=FStar.BitVector.fsti(56,8-56,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.BitVector.bv_t @x0))
      (HasType @x2 (FStar.BitVector.bv_t @x0)))
     (HasType (FStar.BitVector.logxor_vec @x0 @x1 @x2) (FStar.BitVector.bv_t @x0)))
    :pattern ((FStar.BitVector.logxor_vec @x0 @x1 @x2))
    :qid typing_FStar.BitVector.logxor_vec))
  :named typing_FStar.BitVector.logxor_vec))
; free var typing
;;; Fact-ids: Name FStar.Int.lognot; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(271,4-271,10); use=FStar.Int.fsti(271,4-271,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.lognot @x0 @x1) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.lognot @x0 @x1))
    :qid typing_FStar.Int.lognot))
  :named typing_FStar.Int.lognot))
; free var typing
;;; Fact-ids: Name FStar.Int.logxor; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(265,4-265,10); use=FStar.Int.fsti(265,4-265,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.logxor @x0 @x1 @x2) (FStar.Int.int_t @x0)))
    :pattern ((FStar.Int.logxor @x0 @x1 @x2))
    :qid typing_FStar.Int.logxor))
  :named typing_FStar.Int.logxor))
; free var typing
;;; Fact-ids: Name FStar.Int.nth; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(240,4-240,7); use=FStar.Int.fsti(240,4-240,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (HasType (FStar.Int.nth @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Int.nth @x0 @x1 @x2))
    :qid typing_FStar.Int.nth))
  :named typing_FStar.Int.nth))
; free var typing
;;; Fact-ids: Name FStar.Int.sub; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(109,4-109,7); use=FStar.Int.fsti(109,4-109,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      ;; def=FStar.Int.fsti(111,16-111,32); use=FStar.Int.fsti(111,16-111,32)
      (Valid
       ;; def=FStar.Int.fsti(111,16-111,32); use=FStar.Int.fsti(111,16-111,32)
       (FStar.Int.size (Prims.op_Subtraction @x1 @x2) @x0))
      (HasType @x0 Prims.pos)
      (HasType @x1 (FStar.Int.int_t @x0))
      (HasType @x2 (FStar.Int.int_t @x0)))
     (HasType (FStar.Int.sub @x0 @x1 @x2) (Tm_refine_dcbbaccec0a9dbd3681a14f97d5258f4 @x0)))
    :pattern ((FStar.Int.sub @x0 @x1 @x2))
    :qid typing_FStar.Int.sub))
  :named typing_FStar.Int.sub))
; free var typing
;;; Fact-ids: Name FStar.Int128.logxor; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(60,4-60,10); use=FStar.Int128.fst(60,4-60,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Int128.t) (HasType @x1 FStar.Int128.t))
     (HasType (FStar.Int128.logxor @x0 @x1) (Tm_refine_2190e73f08edb5e961ea99644a5f6aa6 @x0 @x1)))
    :pattern ((FStar.Int128.logxor @x0 @x1))
    :qid typing_FStar.Int128.logxor))
  :named typing_FStar.Int128.logxor))
; free var typing
;;; Fact-ids: Name FStar.Int128.shift_arithmetic_right; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(70,4-70,26); use=FStar.Int128.fst(70,4-70,26)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int128.fsti(109,12-109,28); use=FStar.Int128.fst(70,4-70,26)
      (< (BoxInt_proj_0 (FStar.UInt32.v @x1)) (BoxInt_proj_0 (BoxInt 128)))
      (HasType @x0 FStar.Int128.t)
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType
      (FStar.Int128.shift_arithmetic_right @x0 @x1)
      (Tm_refine_30b9049cb2adda82039acaac6c2ffa12 @x0 @x1)))
    :pattern ((FStar.Int128.shift_arithmetic_right @x0 @x1))
    :qid typing_FStar.Int128.shift_arithmetic_right))
  :named typing_FStar.Int128.shift_arithmetic_right))
; free var typing
;;; Fact-ids: Name FStar.Int128.sub; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fst(50,4-50,7); use=FStar.Int128.fst(50,4-50,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int128.fsti(59,12-59,32); use=FStar.Int128.fst(50,4-50,7)
      (Valid
       ;; def=FStar.Int128.fsti(59,12-59,32); use=FStar.Int128.fst(50,4-50,7)
       (FStar.Int.size (Prims.op_Subtraction (FStar.Int128.v @x0) (FStar.Int128.v @x1)) (BoxInt 128)))
      (HasType @x0 FStar.Int128.t)
      (HasType @x1 FStar.Int128.t))
     (HasType (FStar.Int128.sub @x0 @x1) (Tm_refine_659e55e38139824ea2eb3ddc3c5a545a @x0 @x1)))
    :pattern ((FStar.Int128.sub @x0 @x1))
    :qid typing_FStar.Int128.sub))
  :named typing_FStar.Int128.sub))
; free var typing
;;; Fact-ids: Name FStar.UInt.lognot; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(308,4-308,10); use=FStar.UInt.fsti(308,4-308,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.pos) (HasType @x1 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.lognot @x0 @x1) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.lognot @x0 @x1))
    :qid typing_FStar.UInt.lognot))
  :named typing_FStar.UInt.lognot))
; free var typing
;;; Fact-ids: Name FStar.UInt.sub_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(112,4-112,11); use=FStar.UInt.fsti(112,4-112,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.sub_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.sub_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.sub_mod))
  :named typing_FStar.UInt.sub_mod))
; free var typing
;;; Fact-ids: Name Prims.abs; Namespace Prims
(assert
 (! ;; def=Prims.fst(679,4-679,7); use=Prims.fst(679,4-679,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.abs @x0) Prims.int))
    :pattern ((Prims.abs @x0))
    :qid typing_Prims.abs))
  :named typing_Prims.abs))
; free var typing
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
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
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_ca85c36eb10e9a2f43f93fc90550499d () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_ca85c36eb10e9a2f43f93fc90550499d (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ca85c36eb10e9a2f43f93fc90550499d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int128.fsti(157,11-157,33); use=FStar.Int128.fsti(157,11-157,33)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ca85c36eb10e9a2f43f93fc90550499d)
     (and
      (HasTypeFuel @u0 @x1 FStar.Int128.t)
      ;; def=FStar.Int128.fsti(157,16-157,31); use=FStar.Int128.fsti(157,16-157,31)
      (< (BoxInt_proj_0 (FStar.Int.min_int (BoxInt 128))) (BoxInt_proj_0 (FStar.Int128.v @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ca85c36eb10e9a2f43f93fc90550499d))
    :qid refinement_interpretation_Tm_refine_ca85c36eb10e9a2f43f93fc90550499d))
  :named refinement_interpretation_Tm_refine_ca85c36eb10e9a2f43f93fc90550499d))
; haseq for Tm_refine_ca85c36eb10e9a2f43f93fc90550499d
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ca85c36eb10e9a2f43f93fc90550499d))
   (Valid (Prims.hasEq U_zero FStar.Int128.t)))
  :named haseqTm_refine_ca85c36eb10e9a2f43f93fc90550499d))
(declare-fun Tm_refine_33c4f2300f1544e298b388900358a643 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_33c4f2300f1544e298b388900358a643 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_33c4f2300f1544e298b388900358a643))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Int.fsti(243,25-243,39); use=FStar.Int128.fsti(162,4-162,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_33c4f2300f1544e298b388900358a643)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Int.fsti(243,32-243,37); use=FStar.Int128.fsti(162,4-162,13)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 128)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_33c4f2300f1544e298b388900358a643))
    :qid refinement_interpretation_Tm_refine_33c4f2300f1544e298b388900358a643))
  :named refinement_interpretation_Tm_refine_33c4f2300f1544e298b388900358a643))
; haseq for Tm_refine_33c4f2300f1544e298b388900358a643
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_33c4f2300f1544e298b388900358a643))
   (Valid (Prims.hasEq U_zero Prims.nat)))
  :named haseqTm_refine_33c4f2300f1544e298b388900358a643))

; Encoding query formula : forall (a: FStar.Int128.t{FStar.Int.min_int 128 < FStar.Int128.v a}).
;   (* - Could not prove post-condition *)
;   FStar.UInt.size 127 32 /\
;   (forall (return_val: FStar.UInt.uint_t 32).
;       return_val == 127 ==>
;       (forall (pure_result: FStar.UInt32.t).
;           FStar.UInt32.v pure_result = 127 ==>
;           127ul == pure_result ==>
;           (forall (pure_result: FStar.Int128.t).
;               FStar.Int.shift_arithmetic_right (FStar.Int128.v a) 127 = FStar.Int128.v pure_result ==>
;               FStar.Int128.shift_arithmetic_right a 127ul == pure_result ==>
;               (forall (k: Prims.pure_post Prims.unit).
;                   (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)}
;                       (forall (pure_result: FStar.Int128.t).
;                           FStar.Int.logxor (FStar.Int128.v a) (FStar.Int128.v pure_result) ==
;                           FStar.Int128.v pure_result ==>
;                           FStar.Int128.logxor a pure_result == pure_result ==>
;                           FStar.Int.size (FStar.Int128.v (FStar.Int128.logxor a pure_result) -
;                               FStar.Int128.v pure_result)
;                             128 /\
;                           (forall (pure_result: FStar.Int128.t).
;                               FStar.Int128.v (FStar.Int128.logxor a pure_result) -
;                               FStar.Int128.v pure_result =
;                               FStar.Int128.v pure_result ==>
;                               FStar.Int128.sub (FStar.Int128.logxor a pure_result) pure_result ==
;                               pure_result ==>
;                               FStar.Int128.v (FStar.Int128.sub (FStar.Int128.logxor a pure_result)
;                                     pure_result) =
;                               Prims.abs (FStar.Int128.v a))) ==>
;                       k x) ==>
;                   (0 <= FStar.Int128.v a == true ==>
;                     (forall (pure_result: Prims.unit).
;                         (FStar.Int.nth (FStar.Int128.v a) 0 = false <==> 0 <= FStar.Int128.v a) ==>
;                         (forall (i: Prims.nat{i < 128}).
;                             FStar.Int.nth (FStar.Int128.v pure_result) i =
;                             FStar.Int.nth (FStar.Int.zero 128) i) /\
;                         (forall (pure_result: Prims.unit).
;                             FStar.Int128.v pure_result = FStar.Int.zero 128 ==>
;                             (forall (pure_result: Prims.unit).
;                                 FStar.Int.logxor (FStar.Int128.v a) (FStar.Int.zero 128) =
;                                 FStar.Int128.v a ==>
;                                 k pure_result)))) /\
;                   (~(0 <= FStar.Int128.v a = true) ==>
;                     (forall (b: Prims.bool).
;                         0 <= FStar.Int128.v a == b ==>
;                         (forall (pure_result: Prims.unit).
;                             (FStar.Int.nth (FStar.Int128.v a) 0 = true <==> FStar.Int128.v a < 0) ==>
;                             (forall (i: Prims.nat{i < 128}).
;                                 FStar.Int.nth (FStar.Int128.v pure_result) i =
;                                 FStar.Int.nth (FStar.Int.ones 128) i) /\
;                             (forall (pure_result: Prims.unit).
;                                 FStar.Int128.v pure_result = FStar.Int.ones 128 ==>
;                                 (forall (pure_result: Prims.unit).
;                                     FStar.Int.logxor (FStar.Int128.v a) (FStar.Int.ones 128) =
;                                     FStar.Int.lognot (FStar.Int128.v a) ==>
;                                     FStar.Int128.v a < 0 /\
;                                     (forall (pure_result: Prims.unit).
;                                         FStar.Int.lognot (FStar.Int128.v a) ==
;                                         FStar.UInt.lognot (FStar.Int128.v a + Prims.pow2 128) ==>
;                                         (forall (pure_result: Prims.unit).
;                                             FStar.UInt.lognot (FStar.Int.to_uint (FStar.Int128.v a)) =
;                                             FStar.UInt.sub_mod (FStar.UInt.sub_mod 0
;                                                   (FStar.Int.to_uint (FStar.Int128.v a)))
;                                               1 ==>
;                                             k pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let ct_abs’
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
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Tm_refine_ca85c36eb10e9a2f43f93fc90550499d)
      ;; def=Prims.fst(427,77-427,89); use=FStar.Int128.fsti(157,64-173,21)
      (and
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(158,37-158,44)
       (or
        label_1
        ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(158,37-158,44)
        (Valid
         ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.Int128.fsti(158,37-158,44)
         (FStar.UInt.size (BoxInt 127) (BoxInt 32))))
       ;; def=Prims.fst(322,2-322,58); use=FStar.Int128.fsti(157,64-173,21)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (FStar.UInt.uint_t (BoxInt 32)))
           ;; def=Prims.fst(322,26-322,41); use=FStar.Int128.fsti(157,64-173,21)
           (= @x1 (BoxInt 127)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(158,27-158,36)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 (FStar.UInt32.t Dummy_value))
              ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.Int128.fsti(158,27-158,36)
              (= (FStar.UInt32.v @x2) (BoxInt 127))
              ;; def=FStar.Int128.fsti(108,34-158,44); use=FStar.Int128.fsti(157,64-173,21)
              (= (FStar.UInt32.uint_to_t (BoxInt 127)) @x2))
             ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(158,16-158,19)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 FStar.Int128.t)
                 ;; def=FStar.Int128.fsti(110,21-110,78); use=FStar.Int128.fsti(158,16-158,19)
                 (=
                  (FStar.Int.shift_arithmetic_right (BoxInt 128) (FStar.Int128.v @x0) (BoxInt 127))
                  (FStar.Int128.v @x3))
                 ;; def=FStar.Int128.fsti(158,6-158,44); use=FStar.Int128.fsti(158,6-158,44)
                 (=
                  (FStar.Int128.shift_arithmetic_right @x0 (FStar.UInt32.uint_to_t (BoxInt 127)))
                  @x3))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Int128.fsti(157,64-173,21)
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                    ;; def=Prims.fst(368,4-368,99); use=FStar.Int128.fsti(157,64-173,21)
                    (forall ((@x5 Term))
                     (! (implies
                       ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(173,5-173,7)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 FStar.Int128.t)
                           ;; def=FStar.Int128.fsti(86,21-86,44); use=FStar.Int128.fsti(173,5-173,7)
                           (=
                            (FStar.Int.logxor (BoxInt 128) (FStar.Int128.v @x0) (FStar.Int128.v @x3))
                            (FStar.Int128.v @x6))
                           ;; def=FStar.Int128.fsti(58,9-173,13); use=FStar.Int128.fsti(157,64-173,21)
                           (= (FStar.Int128.logxor @x0 @x3) @x6))
                          ;; def=Prims.fst(409,29-409,97); use=FStar.Int128.fsti(173,14-173,16)
                          (and
                           ;; def=FStar.Int128.fsti(59,12-59,32); use=FStar.Int128.fsti(173,14-173,16)
                           (or
                            label_2
                            ;; def=FStar.Int128.fsti(59,12-59,32); use=FStar.Int128.fsti(173,14-173,16)
                            (Valid
                             ;; def=FStar.Int128.fsti(59,12-59,32); use=FStar.Int128.fsti(173,14-173,16)
                             (FStar.Int.size
                              (Prims.op_Subtraction
                               (FStar.Int128.v (FStar.Int128.logxor @x0 @x3))
                               (FStar.Int128.v @x3))
                              (BoxInt 128))))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(173,14-173,16)
                           (forall ((@x7 Term))
                            (! (implies
                              (and
                               (HasType @x7 FStar.Int128.t)
                               ;; def=FStar.Int128.fsti(60,21-60,36); use=FStar.Int128.fsti(173,14-173,16)
                               (=
                                (Prims.op_Subtraction
                                 (FStar.Int128.v (FStar.Int128.logxor @x0 @x3))
                                 (FStar.Int128.v @x3))
                                (FStar.Int128.v @x7))
                               ;; def=FStar.Int128.fsti(157,40-173,21); use=FStar.Int128.fsti(157,64-173,21)
                               (= (FStar.Int128.sub (FStar.Int128.logxor @x0 @x3) @x3) @x7))
                              ;; def=FStar.Int128.fsti(157,45-157,60); use=FStar.Int128.fsti(173,2-173,21)
                              (or
                               label_3
                               ;; def=FStar.Int128.fsti(157,45-157,60); use=FStar.Int128.fsti(173,2-173,21)
                               (=
                                (FStar.Int128.v (FStar.Int128.sub (FStar.Int128.logxor @x0 @x3) @x3))
                                (Prims.abs (FStar.Int128.v @x0)))))
                             :qid @query.7))))
                         :qid @query.6))
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Int128.fsti(157,64-173,21)
                       (Valid
                        ;; def=Prims.fst(368,86-368,89); use=FStar.Int128.fsti(157,64-173,21)
                        (ApplyTT @x4 @x5)))
                      :weight 0
                      :pattern ((ApplyTT @x4 @x5))
                      :qid @query.5)))
                   ;; def=Prims.fst(355,2-355,39); use=FStar.Int128.fsti(157,64-173,21)
                   (and
                    (implies
                     ;; def=FStar.Int128.fsti(159,5-159,13); use=FStar.Int128.fsti(159,5-159,13)
                     (= (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.Int128.v @x0)) (BoxBool true))
                     ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(161,4-161,21)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.unit)
                         ;; def=FStar.Int.fsti(322,8-322,37); use=FStar.Int128.fsti(161,4-161,21)
                         (iff
                          ;; def=FStar.Int.fsti(322,9-322,24); use=FStar.Int128.fsti(161,4-161,21)
                          (=
                           (FStar.Int.nth (BoxInt 128) (FStar.Int128.v @x0) (BoxInt 0))
                           (BoxBool false))
                          ;; def=FStar.Int.fsti(322,30-322,36); use=FStar.Int128.fsti(161,4-161,21)
                          (<= (BoxInt_proj_0 (BoxInt 0)) (BoxInt_proj_0 (FStar.Int128.v @x0)))))
                        ;; def=Prims.fst(409,29-409,97); use=FStar.Int128.fsti(162,4-162,13)
                        (and
                         ;; def=FStar.Int.fsti(243,18-243,58); use=FStar.Int128.fsti(162,4-162,13)
                         (forall ((@x6 Term))
                          (! (implies
                            (HasType @x6 Tm_refine_33c4f2300f1544e298b388900358a643)
                            ;; def=FStar.Int.fsti(243,41-243,58); use=FStar.Int128.fsti(162,4-162,13)
                            (or
                             label_4
                             ;; def=FStar.Int.fsti(243,41-243,58); use=FStar.Int128.fsti(162,4-162,13)
                             (=
                              (FStar.Int.nth (BoxInt 128) (FStar.Int128.v @x3) @x6)
                              (FStar.Int.nth (BoxInt 128) (FStar.Int.zero (BoxInt 128)) @x6))))
                           :qid @query.9))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(162,4-162,13)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=FStar.Int.fsti(244,17-244,22); use=FStar.Int128.fsti(162,4-162,13)
                             (= (FStar.Int128.v @x3) (FStar.Int.zero (BoxInt 128))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(163,4-163,18)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.Int.fsti(345,33-345,59); use=FStar.Int128.fsti(163,4-163,18)
                                (=
                                 (FStar.Int.logxor
                                  (BoxInt 128)
                                  (FStar.Int128.v @x0)
                                  (FStar.Int.zero (BoxInt 128)))
                                 (FStar.Int128.v @x0)))
                               ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fsti(163,4-163,18)
                               (Valid
                                ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fsti(163,4-163,18)
                                (ApplyTT @x4 @x7)))
                              :qid @query.11)))
                           :qid @query.10))))
                       :qid @query.8)))
                    (implies
                     ;; def=Prims.fst(355,19-355,21); use=FStar.Int128.fsti(157,64-173,21)
                     (not
                      ;; def=FStar.Int128.fsti(159,5-159,13); use=FStar.Int128.fsti(159,5-159,13)
                      (= (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.Int128.v @x0)) (BoxBool true)))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Int128.fsti(157,64-173,21)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.bool)
                         ;; def=FStar.Int128.fsti(159,5-171,46); use=FStar.Int128.fsti(159,5-171,46)
                         (= (Prims.op_LessThanOrEqual (BoxInt 0) (FStar.Int128.v @x0)) @x5))
                        ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(167,4-167,21)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.unit)
                            ;; def=FStar.Int.fsti(319,8-319,35); use=FStar.Int128.fsti(167,4-167,21)
                            (iff
                             ;; def=FStar.Int.fsti(319,9-319,23); use=FStar.Int128.fsti(167,4-167,21)
                             (=
                              (FStar.Int.nth (BoxInt 128) (FStar.Int128.v @x0) (BoxInt 0))
                              (BoxBool true))
                             ;; def=FStar.Int.fsti(319,29-319,34); use=FStar.Int128.fsti(167,4-167,21)
                             (< (BoxInt_proj_0 (FStar.Int128.v @x0)) (BoxInt_proj_0 (BoxInt 0)))))
                           ;; def=Prims.fst(409,29-409,97); use=FStar.Int128.fsti(168,4-168,13)
                           (and
                            ;; def=FStar.Int.fsti(243,18-243,58); use=FStar.Int128.fsti(168,4-168,13)
                            (forall ((@x7 Term))
                             (! (implies
                               (HasType @x7 Tm_refine_33c4f2300f1544e298b388900358a643)
                               ;; def=FStar.Int.fsti(243,41-243,58); use=FStar.Int128.fsti(168,4-168,13)
                               (or
                                label_5
                                ;; def=FStar.Int.fsti(243,41-243,58); use=FStar.Int128.fsti(168,4-168,13)
                                (=
                                 (FStar.Int.nth (BoxInt 128) (FStar.Int128.v @x3) @x7)
                                 (FStar.Int.nth (BoxInt 128) (FStar.Int.ones (BoxInt 128)) @x7))))
                              :qid @query.14))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(168,4-168,13)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.unit)
                                ;; def=FStar.Int.fsti(244,17-244,22); use=FStar.Int128.fsti(168,4-168,13)
                                (= (FStar.Int128.v @x3) (FStar.Int.ones (BoxInt 128))))
                               ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(169,4-169,18)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.unit)
                                   ;; def=FStar.Int.fsti(348,33-348,69); use=FStar.Int128.fsti(169,4-169,18)
                                   (=
                                    (FStar.Int.logxor
                                     (BoxInt 128)
                                     (FStar.Int128.v @x0)
                                     (FStar.Int.ones (BoxInt 128)))
                                    (FStar.Int.lognot (BoxInt 128) (FStar.Int128.v @x0))))
                                  ;; def=Prims.fst(409,29-409,97); use=FStar.Int128.fsti(170,4-170,19)
                                  (and
                                   ;; def=FStar.Int.fsti(357,12-357,17); use=FStar.Int128.fsti(170,4-170,19)
                                   (or
                                    label_6
                                    ;; def=FStar.Int.fsti(357,12-357,17); use=FStar.Int128.fsti(170,4-170,19)
                                    (<
                                     (BoxInt_proj_0 (FStar.Int128.v @x0))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(170,4-170,19)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Prims.unit)
                                       ;; def=FStar.Int.fsti(358,12-358,51); use=FStar.Int128.fsti(170,4-170,19)
                                       (=
                                        (FStar.Int.lognot (BoxInt 128) (FStar.Int128.v @x0))
                                        (FStar.UInt.lognot
                                         (BoxInt 128)
                                         (Prims.op_Addition
                                          (FStar.Int128.v @x0)
                                          (Prims.pow2 (BoxInt 128))))))
                                      ;; def=Prims.fst(409,36-409,97); use=FStar.Int128.fsti(171,9-171,27)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType @x10 Prims.unit)
                                          ;; def=FStar.UInt.fsti(643,8-643,47); use=FStar.Int128.fsti(171,9-171,27)
                                          (=
                                           (FStar.UInt.lognot
                                            (BoxInt 128)
                                            (FStar.Int.to_uint (BoxInt 128) (FStar.Int128.v @x0)))
                                           (FStar.UInt.sub_mod
                                            (BoxInt 128)
                                            (FStar.UInt.sub_mod
                                             (BoxInt 128)
                                             (BoxInt 0)
                                             (FStar.Int.to_uint (BoxInt 128) (FStar.Int128.v @x0)))
                                            (BoxInt 1))))
                                         ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fsti(171,9-171,27)
                                         (Valid
                                          ;; def=Prims.fst(409,83-409,96); use=FStar.Int128.fsti(171,9-171,27)
                                          (ApplyTT @x4 @x10)))
                                        :qid @query.18)))
                                     :qid @query.17))))
                                 :qid @query.16)))
                              :qid @query.15))))
                          :qid @query.13)))
                       :qid @query.12)))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Int128.ct_abs, 1)
; STATUS: unsat
