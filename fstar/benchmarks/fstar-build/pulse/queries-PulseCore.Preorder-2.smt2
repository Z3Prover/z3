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

(declare-fun FStar.IndefiniteDescription.indefinite_description_ghost (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm_@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@assoc_r (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@comm (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@is_unit (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@p (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm_@refine (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@0 (Term) Universe)
; Projector
(declare-fun FStar.PCM.Mkpcm__@a (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@composable (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@one (Term) Term)
; Projector
(declare-fun FStar.PCM.Mkpcm__@op (Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__composable@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__one (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_preserving_upd (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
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
(declare-fun
 FStar.Pervasives.Native.Mktuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_c (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___1
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___2
 (Universe Universe Universe Term Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple3__item___3
 (Universe Universe Universe Term Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun FStar.Preorder.preorder (Universe Term) Term)
(declare-fun FStar.Preorder.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.Preorder.reflexive (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Preorder.transitive (Universe Term Term) Term)
(declare-fun FStar.Real.one (Dummy_sort) Term)
(declare-fun FStar.Real.op_Greater_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Less_Equals_Dot (Term Term) Term)
(declare-fun FStar.Real.op_Plus_Dot (Term Term) Term)
(declare-fun FStar.Real.real () Term)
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
(declare-fun Prims.__proj__Cons__item__hd (Universe Term Term) Term)
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
; Constructor
(declare-fun PulseCore.Preorder.Current (Universe Term Term Term Term) Term)
; Projector
(declare-fun PulseCore.Preorder.Current_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Preorder.Current_@a (Term) Term)
; Projector
(declare-fun PulseCore.Preorder.Current_@f (Term) Term)
; Projector
(declare-fun PulseCore.Preorder.Current_@h (Term) Term)
; Projector
(declare-fun PulseCore.Preorder.Current_@p (Term) Term)
; Constructor
(declare-fun PulseCore.Preorder.Witnessed (Universe Term Term Term) Term)
; Projector
(declare-fun PulseCore.Preorder.Witnessed_@0 (Term) Universe)
; Projector
(declare-fun PulseCore.Preorder.Witnessed_@_0 (Term) Term)
; Projector
(declare-fun PulseCore.Preorder.Witnessed_@a (Term) Term)
; Projector
(declare-fun PulseCore.Preorder.Witnessed_@p (Term) Term)
; Uninterpreted name for impure function
(declare-fun PulseCore.Preorder.assoc_l@tok (Universe) Term)
; Uninterpreted name for impure function
(declare-fun PulseCore.Preorder.assoc_r@tok (Universe) Term)
(declare-fun PulseCore.Preorder.extends (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.extends@tok (Universe) Term)
(declare-fun PulseCore.Preorder.extends_ (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.extends_.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.extends_@tok (Universe) Term)
(declare-fun PulseCore.Preorder.hist (Universe Term Term) Term)
; Constructor
(declare-fun PulseCore.Preorder.history (Universe Term Term) Term)
; token
(declare-fun PulseCore.Preorder.history@tok (Universe) Term)
(declare-fun PulseCore.Preorder.history_composable (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.history_composable@tok (Universe) Term)
(declare-fun PulseCore.Preorder.history_compose (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.history_compose@tok (Universe) Term)
(declare-fun PulseCore.Preorder.induces_preorder (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun PulseCore.Preorder.lem_is_unit@tok (Universe) Term)
(declare-fun PulseCore.Preorder.p_composable (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.p_composable@tok (Universe) Term)
(declare-fun PulseCore.Preorder.p_op (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.p_op@tok (Universe) Term)
(declare-fun PulseCore.Preorder.pcm_history (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.pcm_history_preorder (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.pcm_history_preorder@tok (Universe) Term)
(declare-fun PulseCore.Preorder.qhistory (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.qhistory.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.unit_history (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.uu___is_Current (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.uu___is_Witnessed (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.vhist (Universe Term Term) Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_2bb584767ab55cd1adac99661e3bf03e (Universe Term Term) Term)
(declare-fun Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_5fa10f0f276cff829eebea92291b7a59 (Universe Term Term) Term)
(declare-fun Tm_abs_676eed8bbb7d02041908c16ec3dd7843 (Universe Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1 (Term Universe Term Term Term Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_d414ac47f898e6d572d39799778bcd7f (Universe Term Term) Term)
(declare-fun Tm_abs_da3949bbae6a9c95316e14df5c83b6bf (Universe Term Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
(declare-fun Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 (Term Universe Term Term) Term)
; preorder (hist q)
(declare-fun Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 (Universe) Term)
; f: frame_preserving_upd p x y -> Prims.GTot prop
(declare-fun Tm_arrow_30e5b05cda0fbfd4708e6e5739881621 (Universe Term Term Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; h0: hist q -> h1: hist q -> prop
(declare-fun Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; h0: history a p -> h1: history a p {history_composable h0 h1} -> history a p
(declare-fun Tm_arrow_6e574c917c0a02a3157e13edf9672c58 (Universe) Term)
; _: history a p -> prop
(declare-fun Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 (Universe Term Term) Term)
; q: preorder a -> symrel (hist q)
(declare-fun Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 (Universe) Term)
; symrel (history a p)
(declare-fun Tm_arrow_993c5365849cc06f297732ecbae4fbb8 (Universe) Term)
; h0: history a p -> h1: history a p -> prop
(declare-fun Tm_arrow_a888148f8d611d39df3725b7d2673ca6 (Universe Term Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; preorder (history a p)
(declare-fun Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90 (Universe) Term)
; x: hist q -> y: hist q -> prop
(declare-fun Tm_arrow_bba605a74b44ed1489e475ecb5b72988 (Universe Term Term) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; v: a{p.refine v /\ compatible p x v}   -> v_new:     a       { p.refine v_new /\ compatible p y v_new /\         (forall (frame: a{composable p x frame}). {:pattern composable p x frame}             composable p y frame /\ (op p x frame == v ==> op p y frame == v_new)) }
(declare-fun Tm_arrow_e64b5bb03c41d368188b20cb09670a72 (Universe Term Term Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; q: preorder a -> x: hist q -> y: hist q {p_composable q x y} -> hist q
(declare-fun Tm_arrow_fd48b904c968fa832ef16b8201dd2eff (Universe) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_1817f777d5994383ef13cd5575240364 (Universe Term Term) Term)
(declare-fun Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b (Universe Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_6f7ed314c16302398e68803a14017f08 (Universe Term) Term)
(declare-fun Tm_refine_8157fde0532d9ef693c74298825c2165 (Universe Term Term Term) Term)
(declare-fun Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 (Universe Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_bda0467d3cd9f0c6146626736bff2d1a (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_f001a15dbb3398df80eb881866d70917 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
(declare-fun Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca (Universe Term Term Term Term Term) Term)
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 167)
  (=
   __@x0
   (FStar.PCM.Mkpcm
    (FStar.PCM.Mkpcm_@0 __@x0)
    (FStar.PCM.Mkpcm_@a __@x0)
    (FStar.PCM.Mkpcm_@p __@x0)
    (FStar.PCM.Mkpcm_@comm __@x0)
    (FStar.PCM.Mkpcm_@assoc __@x0)
    (FStar.PCM.Mkpcm_@assoc_r __@x0)
    (FStar.PCM.Mkpcm_@is_unit __@x0)
    (FStar.PCM.Mkpcm_@refine __@x0)))))
; Discriminator definition
(define-fun is-FStar.PCM.Mkpcm_ ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 116)
  (=
   __@x0
   (FStar.PCM.Mkpcm_
    (FStar.PCM.Mkpcm__@0 __@x0)
    (FStar.PCM.Mkpcm__@a __@x0)
    (FStar.PCM.Mkpcm__@composable __@x0)
    (FStar.PCM.Mkpcm__@op __@x0)
    (FStar.PCM.Mkpcm__@one __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Mktuple3 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 153)
  (=
   __@x0
   (FStar.Pervasives.Native.Mktuple3
    (FStar.Pervasives.Native.Mktuple3_@0 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_a __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_b __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_c __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_1 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_2 __@x0)
    (FStar.Pervasives.Native.Mktuple3_@_3 __@x0)))))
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
; Discriminator definition
(define-fun is-PulseCore.Preorder.Current ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 227)
  (=
   __@x0
   (PulseCore.Preorder.Current
    (PulseCore.Preorder.Current_@0 __@x0)
    (PulseCore.Preorder.Current_@a __@x0)
    (PulseCore.Preorder.Current_@p __@x0)
    (PulseCore.Preorder.Current_@h __@x0)
    (PulseCore.Preorder.Current_@f __@x0)))))
; Discriminator definition
(define-fun is-PulseCore.Preorder.Witnessed ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 222)
  (=
   __@x0
   (PulseCore.Preorder.Witnessed
    (PulseCore.Preorder.Witnessed_@0 __@x0)
    (PulseCore.Preorder.Witnessed_@a __@x0)
    (PulseCore.Preorder.Witnessed_@p __@x0)
    (PulseCore.Preorder.Witnessed_@_0 __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.length @u0 @x1 @x2)
     (FStar.List.Tot.Base.length.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4)
     (PulseCore.Preorder.extends_.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
  :named @fuel_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3)
     (PulseCore.Preorder.qhistory.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named @fuel_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.length.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_PulseCore.Preorder.extends_.fuel_instrumented))
  :named @fuel_irrelevance_PulseCore.Preorder.extends_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (PulseCore.Preorder.qhistory.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named @fuel_irrelevance_PulseCore.Preorder.qhistory.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_0585ebd192071c9a58110f2cf339dcdc))
  :named @kick_partial_app_0585ebd192071c9a58110f2cf339dcdc))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
  :named @kick_partial_app_0e41bd5535a60f0356979a0b04aac177))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_1a76fa05b5cac31cbb262ab9c4328423))
  :named @kick_partial_app_1a76fa05b5cac31cbb262ab9c4328423))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_25437b8a2c5460078d398cd53f6e40bc))
  :named @kick_partial_app_25437b8a2c5460078d398cd53f6e40bc))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_2b1b9239ac4ac21b29ee15804adb9dcb))
  :named @kick_partial_app_2b1b9239ac4ac21b29ee15804adb9dcb))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
  :named @kick_partial_app_335fda1b48d36a3424186cffa635ae8d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_436db091fc4b2d56197d3841696181df))
  :named @kick_partial_app_436db091fc4b2d56197d3841696181df))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_subframe; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
  :named @kick_partial_app_446083375284ce3ccac9d7ed9c1402f0))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_length_eq; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_44f88e2f9bf077926a137dd47b445cbf))
  :named @kick_partial_app_44f88e2f9bf077926a137dd47b445cbf))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
  :named @kick_partial_app_45afe2678f3414e63b2e7eb69ecddacc))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_of_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_471f87c3ab416b21b520c5c4b75df401))
  :named @kick_partial_app_471f87c3ab416b21b520c5c4b75df401))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_disjunction; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_621ebf117a03910b00408fb89bebaf92))
  :named @kick_partial_app_621ebf117a03910b00408fb89bebaf92))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_663a26f1120269d3ca15867ecca0762a))
  :named @kick_partial_app_663a26f1120269d3ca15867ecca0762a))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_nil; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_6b386d3abe2769b9311849df83e1c9b8))
  :named @kick_partial_app_6b386d3abe2769b9311849df83e1c9b8))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
  :named @kick_partial_app_6fa2ebc6a9c778cf6b31ffddfc3e3608))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.history_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.history_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.history_composable @u0 @x1 @x2))
    :qid @kick_partial_app_74eba61d753652a64fbb0c579172efe1))
  :named @kick_partial_app_74eba61d753652a64fbb0c579172efe1))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_758a09548358d2e217bb8dff1796e4f7))
  :named @kick_partial_app_758a09548358d2e217bb8dff1796e4f7))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
  :named @kick_partial_app_771bb4582ca119ee2ee1395d0ea2d5ee))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_7fc6152ea8f1c571b07f19a758fb2715))
  :named @kick_partial_app_7fc6152ea8f1c571b07f19a758fb2715))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_82b53343c57e4526ce04778d45967c33))
  :named @kick_partial_app_82b53343c57e4526ce04778d45967c33))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
  :named @kick_partial_app_85714b9340a4bfdcd1f384952d3dd7ee))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_of_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_8574ea1d2870aab31fc66be73a3b1eb8))
  :named @kick_partial_app_8574ea1d2870aab31fc66be73a3b1eb8))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
  :named @kick_partial_app_95fe4ee9ca85a4800072dfe9b58cae5f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
  :named @kick_partial_app_9ccdf930e1b77ca6b448205da2711b53))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_op@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_abbc5cfea7625a6e2d104b3e96b87ba1))
  :named @kick_partial_app_abbc5cfea7625a6e2d104b3e96b87ba1))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_related_head; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_abbf0f28a59da21066de765bb741e5b4))
  :named @kick_partial_app_abbf0f28a59da21066de765bb741e5b4))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b1d19268ee005db70d79125407c35261))
  :named @kick_partial_app_b1d19268ee005db70d79125407c35261))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c1b88e7837dddfb31917b981946ed6a7))
  :named @kick_partial_app_c1b88e7837dddfb31917b981946ed6a7))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c5d68eb3438047083f46dbafca626914))
  :named @kick_partial_app_c5d68eb3438047083f46dbafca626914))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
  :named @kick_partial_app_c7c6d078d7716cd3715265ca8fa0ce55))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_cb208d2c4567afa765ac07cd0dadd1c0))
  :named @kick_partial_app_cb208d2c4567afa765ac07cd0dadd1c0))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_ccbc19957184bab9df664cbaa8d29012))
  :named @kick_partial_app_ccbc19957184bab9df664cbaa8d29012))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.history_compose@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_d134c10db98e8faee1998256a0f36c6c))
  :named @kick_partial_app_d134c10db98e8faee1998256a0f36c6c))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extend_history; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_dff003c6321b565bfab72d0be063d9a4))
  :named @kick_partial_app_dff003c6321b565bfab72d0be063d9a4))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
  :named @kick_partial_app_e39de8fa8c83fe1c962f11e7cc182d47))
; interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_332060865f066facd747a5d9fce4066e @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named FStar.PCM_interpretation_Tm_arrow_332060865f066facd747a5d9fce4066e))
; interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x1 @x3 @x5 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x1 @x3 @x4 @x5 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.2))
      ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named FStar.PCM_interpretation_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x1)
         (HasType (ApplyTT @x0 @x4) (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x1 @x3 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named FStar.PCM_interpretation_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x2 @u1 @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named FStar.PCM_interpretation_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1))
     (and
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm_ @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.PCM.symrel @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named FStar.PCM_interpretation_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named FStar.PCM_interpretation_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x1 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x4) @x5)
          (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x1 @x3 @x4 @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named FStar.PCM_interpretation_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 @x1)
          (HasType @x6 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x1 @x3 @x4 @x5)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)
          (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x1 @x3 @x5 @x6 @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.2))
      ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x1) (HasType @x5 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named FStar.PCM_interpretation_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3))
     (and
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 @x1)
          (HasType @x5 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 @x1) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x1 @u2 @x3)))
    :qid FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named FStar.PCM_interpretation_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.PCM_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u1 @x2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u1 @x2 @x3 @x5 @x4 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
  :named FStar.PCM_interpretation_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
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
; interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.Preorder.preorder @u1 (PulseCore.Preorder.hist @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
  :named PulseCore.Preorder_interpretation_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
; interpretation_Tm_arrow_30e5b05cda0fbfd4708e6e5739881621
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,20-36,46); use=PulseCore.Preorder.fst(36,17-36,47)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_30e5b05cda0fbfd4708e6e5739881621 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=PulseCore.Preorder.fst(36,20-36,46); use=PulseCore.Preorder.fst(36,17-36,47)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (FStar.PCM.frame_preserving_upd @u1 @x2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x6) Prims.prop))
        :pattern ((ApplyTT @x0 @x6))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_30e5b05cda0fbfd4708e6e5739881621.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_30e5b05cda0fbfd4708e6e5739881621 @u1 @x2 @x3 @x4 @x5)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_30e5b05cda0fbfd4708e6e5739881621))
  :named PulseCore.Preorder_interpretation_Tm_arrow_30e5b05cda0fbfd4708e6e5739881621))
; interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.2))
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.3))
      ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
  :named PulseCore.Preorder_interpretation_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
; interpretation_Tm_arrow_6e574c917c0a02a3157e13edf9672c58
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,16-310,15); use=PulseCore.Preorder.fst(309,21-310,15)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6e574c917c0a02a3157e13edf9672c58 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(281,16-310,15); use=PulseCore.Preorder.fst(309,21-310,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.Preorder.history @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_6e574c917c0a02a3157e13edf9672c58.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(281,16-310,15); use=PulseCore.Preorder.fst(309,21-310,15)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_6e574c917c0a02a3157e13edf9672c58.2))
      ;; def=PulseCore.Preorder.fst(281,16-310,15); use=PulseCore.Preorder.fst(309,21-310,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_6e574c917c0a02a3157e13edf9672c58.3))
      ;; def=PulseCore.Preorder.fst(281,16-310,15); use=PulseCore.Preorder.fst(309,21-310,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_6e574c917c0a02a3157e13edf9672c58.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6e574c917c0a02a3157e13edf9672c58 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_6e574c917c0a02a3157e13edf9672c58))
  :named PulseCore.Preorder_interpretation_Tm_arrow_6e574c917c0a02a3157e13edf9672c58))
; interpretation_Tm_arrow_8bfc7956475513eba3ab6a499476ffe7
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(297,11-297,24); use=PulseCore.Preorder.fst(371,2-380,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Preorder.fst(297,11-297,24); use=PulseCore.Preorder.fst(371,2-380,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_8bfc7956475513eba3ab6a499476ffe7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u1 @x2 @x3)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_8bfc7956475513eba3ab6a499476ffe7))
  :named PulseCore.Preorder_interpretation_Tm_arrow_8bfc7956475513eba3ab6a499476ffe7))
; interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.symrel @u1 (PulseCore.Preorder.hist @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
  :named PulseCore.Preorder_interpretation_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
; interpretation_Tm_arrow_993c5365849cc06f297732ecbae4fbb8
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,16-297,24); use=PulseCore.Preorder.fst(296,24-297,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_993c5365849cc06f297732ecbae4fbb8 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(281,16-297,24); use=PulseCore.Preorder.fst(296,24-297,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.symrel @u1 (PulseCore.Preorder.history @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_993c5365849cc06f297732ecbae4fbb8.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(281,16-297,24); use=PulseCore.Preorder.fst(296,24-297,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_993c5365849cc06f297732ecbae4fbb8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_993c5365849cc06f297732ecbae4fbb8 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_993c5365849cc06f297732ecbae4fbb8))
  :named PulseCore.Preorder_interpretation_Tm_arrow_993c5365849cc06f297732ecbae4fbb8))
; interpretation_Tm_arrow_a888148f8d611d39df3725b7d2673ca6
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(297,11-297,24); use=PulseCore.Preorder.fst(297,11-297,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a888148f8d611d39df3725b7d2673ca6 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Preorder.fst(297,11-297,24); use=PulseCore.Preorder.fst(297,11-297,24)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.history @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_a888148f8d611d39df3725b7d2673ca6.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(297,11-297,24); use=PulseCore.Preorder.fst(297,11-297,24)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_a888148f8d611d39df3725b7d2673ca6.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a888148f8d611d39df3725b7d2673ca6 @u1 @x2 @x3)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_a888148f8d611d39df3725b7d2673ca6))
  :named PulseCore.Preorder_interpretation_Tm_arrow_a888148f8d611d39df3725b7d2673ca6))
; interpretation_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,16-383,55); use=PulseCore.Preorder.fst(383,26-383,55)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(281,16-383,55); use=PulseCore.Preorder.fst(383,26-383,55)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.Preorder.preorder @u1 (PulseCore.Preorder.history @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(281,16-383,55); use=PulseCore.Preorder.fst(383,26-383,55)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90))
  :named PulseCore.Preorder_interpretation_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90))
; interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
      (forall ((@x4 Term))
       (! (implies (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)) (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u1 @x2 @x3)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
  :named PulseCore.Preorder_interpretation_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
; interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u1))
     (and
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (PulseCore.Preorder.hist @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.2))
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.3))
      ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
  :named PulseCore.Preorder_interpretation_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
; Assumption: FStar.Pervasives.Native.tuple3__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (forall ((@x3 Term) (@x4 Term) (@x5 Term))
     (! (implies
       (and
        (HasType @x3 (Tm_type @u0))
        (HasType @x4 (Tm_type @u1))
        (HasType @x5 (Tm_type @u2))
        (Valid (Prims.hasEq @u0 @x3))
        (Valid (Prims.hasEq @u1 @x4))
        (Valid (Prims.hasEq @u2 @x5)))
       (Valid
        (Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))))
      :pattern
       ((Prims.hasEq
         (U_max (U_max @u0 @u2) @u1)
         (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
      :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
  :named assumption_FStar.Pervasives.Native.tuple3__uu___haseq))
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
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 167 (Term_constr_id (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.PCM.Mkpcm))
  :named constructor_distinct_FStar.PCM.Mkpcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 116 (Term_constr_id (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.PCM.Mkpcm_))
  :named constructor_distinct_FStar.PCM.Mkpcm_))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 153 (Term_constr_id (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple3))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 227 (Term_constr_id (PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4)))
    :pattern ((PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_PulseCore.Preorder.Current))
  :named constructor_distinct_PulseCore.Preorder.Current))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 222 (Term_constr_id (PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3)))
    :pattern ((PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3))
    :qid constructor_distinct_PulseCore.Preorder.Witnessed))
  :named constructor_distinct_PulseCore.Preorder.Witnessed))
; Constructor distinct
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,5-281,12); use=PulseCore.Preorder.fst(281,5-281,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 215 (Term_constr_id (PulseCore.Preorder.history @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.history @u0 @x1 @x2))
    :qid constructor_distinct_PulseCore.Preorder.history))
  :named constructor_distinct_PulseCore.Preorder.history))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (HasTypeFuel @u0 @x9 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x9))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x9 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x9 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x9 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x9 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x9 @u1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid data_elim_FStar.PCM.Mkpcm))
  :named data_elim_FStar.PCM.Mkpcm))
; data constructor typing elim
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x6))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x6 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid data_elim_FStar.PCM.Mkpcm_))
  :named data_elim_FStar.PCM.Mkpcm_))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (HasTypeFuel @u0 @x10 (Tm_type @u1))
      (HasTypeFuel @u0 @x11 (Tm_type @u2))
      (HasTypeFuel @u0 @x12 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x10)
      (HasTypeFuel @u0 @x8 @x11)
      (HasTypeFuel @u0 @x9 @x12)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid data_elim_FStar.Pervasives.Native.Mktuple3))
  :named data_elim_FStar.Pervasives.Native.Mktuple3))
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
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)
      (PulseCore.Preorder.history @u1 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (FStar.Preorder.preorder @u1 @x6))
      (HasTypeFuel @u0 @x4 (PulseCore.Preorder.vhist @u1 @x6 @x7))
      (HasTypeFuel @u0 @x5 PulseCore.FractionalPermission.perm)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)
       (PulseCore.Preorder.history @u1 @x6 @x7)))
    :qid data_elim_PulseCore.Preorder.Current))
  :named data_elim_PulseCore.Preorder.Current))
; data constructor typing elim
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Preorder.Witnessed @u1 @x2 @x3 @x4)
      (PulseCore.Preorder.history @u1 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x5 (Tm_type @u1))
      (HasTypeFuel @u0 @x6 (FStar.Preorder.preorder @u1 @x5))
      (HasTypeFuel @u0 @x4 (PulseCore.Preorder.hist @u1 @x5 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Preorder.Witnessed @u1 @x2 @x3 @x4)
       (PulseCore.Preorder.history @u1 @x5 @x6)))
    :qid data_elim_PulseCore.Preorder.Witnessed))
  :named data_elim_PulseCore.Preorder.Witnessed))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.pcm_ @u1 @x2))
      (HasTypeFuel @u0 @x4 (FStar.PCM.lem_commutative @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 (FStar.PCM.lem_assoc_l @u1 @x2 @x3))
      (HasTypeFuel @u0 @x6 (FStar.PCM.lem_assoc_r @u1 @x2 @x3))
      (HasTypeFuel @u0 @x7 (FStar.PCM.lem_is_unit @u1 @x2 @x3))
      (HasTypeFuel @u0 @x8 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x2 @u1)))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8) (FStar.PCM.pcm @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.PCM.symrel @u1 @x2))
      (HasTypeFuel @u0 @x4 (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x2 @u1 @x3))
      (HasTypeFuel @u0 @x5 @x2))
     (HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :pattern ((HasTypeFuel @u0 (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x2)))
    :qid data_typing_intro_FStar.PCM.Mkpcm_@tok))
  :named data_typing_intro_FStar.PCM.Mkpcm_@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x4 (Tm_type @u1))
      (HasTypeFuel @u0 @x5 (Tm_type @u2))
      (HasTypeFuel @u0 @x6 (Tm_type @u3))
      (HasTypeFuel @u0 @x7 @x4)
      (HasTypeFuel @u0 @x8 @x5)
      (HasTypeFuel @u0 @x9 @x6))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x4 @x5 @x6)))
    :qid data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Mktuple3@tok))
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
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasTypeFuel @u0 @x4 (PulseCore.Preorder.vhist @u1 @x2 @x3))
      (HasTypeFuel @u0 @x5 PulseCore.FractionalPermission.perm))
     (HasTypeFuel
      @u0
      (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)
      (PulseCore.Preorder.history @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)
       (PulseCore.Preorder.history @u1 @x2 @x3)))
    :qid data_typing_intro_PulseCore.Preorder.Current@tok))
  :named data_typing_intro_PulseCore.Preorder.Current@tok))
; data constructor typing intro
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasTypeFuel @u0 @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)))
     (HasTypeFuel
      @u0
      (PulseCore.Preorder.Witnessed @u1 @x2 @x3 @x4)
      (PulseCore.Preorder.history @u1 @x2 @x3)))
    :pattern
     ((HasTypeFuel
       @u0
       (PulseCore.Preorder.Witnessed @u1 @x2 @x3 @x4)
       (PulseCore.Preorder.history @u1 @x2 @x3)))
    :qid data_typing_intro_PulseCore.Preorder.Witnessed@tok))
  :named data_typing_intro_PulseCore.Preorder.Witnessed@tok))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4)
     (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.compatible))
  :named defn_equation_FStar.PCM.compatible))
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.preorder_rel @u0 @x1 @x2)
     (Prims.l_and (FStar.Preorder.reflexive @u0 @x1 @x2) (FStar.Preorder.transitive @u0 @x1 @x2)))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.preorder_rel))
  :named defn_equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.reflexive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.reflexive))
  :named defn_equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Preorder.transitive @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid defn_equation_FStar.Preorder.transitive))
  :named defn_equation_FStar.Preorder.transitive))
; Equation for PulseCore.Preorder.induces_preorder
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(35,4-35,20); use=PulseCore.Preorder.fst(35,4-35,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.induces_preorder @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 @x1 @u0 @x2 @x3)))
    :pattern ((PulseCore.Preorder.induces_preorder @u0 @x1 @x2 @x3))
    :qid defn_equation_PulseCore.Preorder.induces_preorder))
  :named defn_equation_PulseCore.Preorder.induces_preorder))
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
;;; Fact-ids: Name PulseCore.Preorder.uu___is_Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.uu___is_Current @u0 @x1 @x2 @x3)
     (BoxBool (is-PulseCore.Preorder.Current @x3)))
    :pattern ((PulseCore.Preorder.uu___is_Current @u0 @x1 @x2 @x3))
    :qid disc_equation_PulseCore.Preorder.Current))
  :named disc_equation_PulseCore.Preorder.Current))
; Discriminator equation
;;; Fact-ids: Name PulseCore.Preorder.uu___is_Witnessed; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.uu___is_Witnessed @u0 @x1 @x2 @x3)
     (BoxBool (is-PulseCore.Preorder.Witnessed @x3)))
    :pattern ((PulseCore.Preorder.uu___is_Witnessed @u0 @x1 @x2 @x3))
    :qid disc_equation_PulseCore.Preorder.Witnessed))
  :named disc_equation_PulseCore.Preorder.Witnessed))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.PCM.compatible
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid equation_FStar.PCM.compatible.1)))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.compatible))
  :named equation_FStar.PCM.compatible))
; Equation for FStar.PCM.composable
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.composable))
  :named equation_FStar.PCM.composable))
; Equation for FStar.PCM.frame_preserving_upd
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(153,5-153,25); use=FStar.PCM.fst(153,5-153,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.frame_preserving_upd))
  :named equation_FStar.PCM.frame_preserving_upd))
; Equation for FStar.PCM.lem_assoc_l
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_l))
  :named equation_FStar.PCM.lem_assoc_l))
; Equation for FStar.PCM.lem_assoc_r
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_assoc_r))
  :named equation_FStar.PCM.lem_assoc_r))
; Equation for FStar.PCM.lem_commutative
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.lem_commutative @u0 @x1 @x2)
     (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_commutative))
  :named equation_FStar.PCM.lem_commutative))
; Equation for FStar.PCM.lem_is_unit
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x1 @u0 @x2))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid equation_FStar.PCM.lem_is_unit))
  :named equation_FStar.PCM.lem_is_unit))
; Equation for FStar.PCM.op
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1)
        (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
       @x3)
      @x4))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.op))
  :named equation_FStar.PCM.op))
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for FStar.Preorder.preorder
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.preorder @u0 @x1) (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid equation_FStar.Preorder.preorder))
  :named equation_FStar.Preorder.preorder))
; Equation for FStar.Preorder.preorder_rel
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.preorder_rel @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(31,2-31,33); use=FStar.Preorder.fst(31,2-31,33)
     (and
      ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
      (Valid
       ;; def=FStar.Preorder.fst(31,2-31,15); use=FStar.Preorder.fst(31,2-31,15)
       (FStar.Preorder.reflexive @u0 @x1 @x2))
      ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
      (Valid
       ;; def=FStar.Preorder.fst(31,19-31,33); use=FStar.Preorder.fst(31,19-31,33)
       (FStar.Preorder.transitive @u0 @x1 @x2))))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid equation_FStar.Preorder.preorder_rel))
  :named equation_FStar.Preorder.preorder_rel))
; Equation for FStar.Preorder.reflexive
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.reflexive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid equation_FStar.Preorder.reflexive.1)))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.reflexive))
  :named equation_FStar.Preorder.reflexive))
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
; Equation for FStar.Preorder.transitive
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.Preorder.transitive @u0 @x1 @x2))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid equation_FStar.Preorder.transitive.1)))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid equation_FStar.Preorder.transitive))
  :named equation_FStar.Preorder.transitive))
; Equation for FStar.Real.one
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
     (FStar.Real.one @u0)
     (BoxReal 1.0))
    :pattern
     (;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
      (FStar.Real.one @u0))
    :qid equation_FStar.Real.one))
  :named equation_FStar.Real.one))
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
; Equation for PulseCore.FractionalPermission.perm
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (= PulseCore.FractionalPermission.perm Tm_refine_588475a4f32aab63f8300c00cddd4868)
  :named equation_PulseCore.FractionalPermission.perm))
; Equation for PulseCore.Preorder.extends
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.extends))
  :named equation_PulseCore.Preorder.extends))
; Equation for PulseCore.Preorder.hist
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,4-94,8); use=PulseCore.Preorder.fst(94,4-94,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.hist @u0 @x1 @x2)
     (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.hist @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.hist))
  :named equation_PulseCore.Preorder.hist))
; Equation for PulseCore.Preorder.history_composable
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(296,4-296,22); use=PulseCore.Preorder.fst(296,4-296,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.history_composable @u0 @x1 @x2)
     (Tm_abs_d414ac47f898e6d572d39799778bcd7f @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.history_composable @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.history_composable))
  :named equation_PulseCore.Preorder.history_composable))
; Equation for PulseCore.Preorder.history_compose
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(309,4-309,19); use=PulseCore.Preorder.fst(309,4-309,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          (PulseCore.Preorder.history @u0 @x1 @x2)
          (PulseCore.Preorder.history @u0 @x1 @x2)
          @x3
          @x4)))
      (ite
       (and
        (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
        (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
       (PulseCore.Preorder.Witnessed
        @u0
        @x1
        @x2
        (PulseCore.Preorder.p_op
         @u0
         @x1
         @x2
         (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
         (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (ite
        (and
         (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
         (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (PulseCore.Preorder.Current
         @u0
         @x1
         @x2
         (PulseCore.Preorder.p_op
          @u0
          @x1
          @x2
          (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))
          (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (PulseCore.Preorder.Current_@f (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (ite
         (and
          (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
          (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (PulseCore.Preorder.Current
          @u0
          @x1
          @x2
          (PulseCore.Preorder.p_op
           @u0
           @x1
           @x2
           (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
           (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
          (PulseCore.Preorder.Current_@f (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (ite
          (and
           (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
           (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
          (PulseCore.Preorder.Current
           @u0
           @x1
           @x2
           (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
           (FStar.Real.op_Plus_Dot
            (PulseCore.Preorder.Current_@f (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
            (PulseCore.Preorder.Current_@f (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
          Tm_unit))))))
    :pattern ((PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Preorder.history_compose))
  :named equation_PulseCore.Preorder.history_compose))
; Equation for PulseCore.Preorder.induces_preorder
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(35,4-35,20); use=PulseCore.Preorder.fst(35,4-35,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (PulseCore.Preorder.induces_preorder @u0 @x1 @x2 @x3))
     ;; def=PulseCore.Preorder.fst(36,2-37,49); use=PulseCore.Preorder.fst(36,2-37,49)
     (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         (HasType @x6 (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x4 @x5))
         (HasType @x7 @x1)
         ;; def=PulseCore.Preorder.fst(37,4-37,14); use=PulseCore.Preorder.fst(37,4-37,14)
         (Valid
          ;; def=PulseCore.Preorder.fst(37,4-37,14); use=PulseCore.Preorder.fst(37,4-37,14)
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2) @x7))
         ;; def=PulseCore.Preorder.fst(37,19-37,35); use=PulseCore.Preorder.fst(37,19-37,35)
         (Valid
          ;; def=PulseCore.Preorder.fst(37,19-37,35); use=PulseCore.Preorder.fst(37,19-37,35)
          (FStar.PCM.compatible @u0 @x1 @x2 @x4 @x7)))
        ;; def=PulseCore.Preorder.fst(37,40-37,49); use=PulseCore.Preorder.fst(37,40-37,49)
        (Valid
         ;; def=PulseCore.Preorder.fst(37,40-37,49); use=PulseCore.Preorder.fst(37,40-37,49)
         (ApplyTT (ApplyTT @x3 @x7) (ApplyTT @x6 @x7))))
       :qid equation_PulseCore.Preorder.induces_preorder.1)))
    :pattern ((PulseCore.Preorder.induces_preorder @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Preorder.induces_preorder))
  :named equation_PulseCore.Preorder.induces_preorder))
; Equation for PulseCore.Preorder.p_composable
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.p_composable))
  :named equation_PulseCore.Preorder.p_composable))
; Equation for PulseCore.Preorder.p_op
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4)
     (let
       ((@lb5
         (Prims.op_GreaterThanOrEqual
          (FStar.List.Tot.Base.length @u0 @x1 @x3)
          (FStar.List.Tot.Base.length @u0 @x1 @x4))))
      (ite
       (= @lb5 (BoxBool true))
       @x3
       (let
         ((@lb6
           (Prims.op_Equality
            Prims.nat
            (FStar.List.Tot.Base.length @u0 @x1 @x3)
            (FStar.List.Tot.Base.length @u0 @x1 @x4))))
        (ite (= @lb6 (BoxBool true)) @x3 @x4)))))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Preorder.p_op))
  :named equation_PulseCore.Preorder.p_op))
; Equation for PulseCore.Preorder.pcm_history
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(370,4-370,15); use=PulseCore.Preorder.fst(370,4-370,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.pcm_history @u0 @x1 @x2)
     (FStar.PCM.Mkpcm
      @u0
      (PulseCore.Preorder.history @u0 @x1 @x2)
      (FStar.PCM.Mkpcm_
       @u0
       (PulseCore.Preorder.history @u0 @x1 @x2)
       (PulseCore.Preorder.history_composable @u0 @x1 @x2)
       (ApplyTT (ApplyTT (PulseCore.Preorder.history_compose@tok @u0) @x1) @x2)
       (PulseCore.Preorder.unit_history @u0 @x1 @x2))
      (Tm_abs_676eed8bbb7d02041908c16ec3dd7843 @u0 @x1 @x2)
      (ApplyTT (ApplyTT (PulseCore.Preorder.assoc_l@tok @u0) @x1) @x2)
      (ApplyTT (ApplyTT (PulseCore.Preorder.assoc_r@tok @u0) @x1) @x2)
      (ApplyTT (ApplyTT (PulseCore.Preorder.lem_is_unit@tok @u0) @x1) @x2)
      (Tm_abs_2bb584767ab55cd1adac99661e3bf03e @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.pcm_history @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.pcm_history))
  :named equation_PulseCore.Preorder.pcm_history))
; Equation for PulseCore.Preorder.pcm_history_preorder
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(383,4-383,24); use=PulseCore.Preorder.fst(383,4-383,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2)
     (Tm_abs_da3949bbae6a9c95316e14df5c83b6bf @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.pcm_history_preorder))
  :named equation_PulseCore.Preorder.pcm_history_preorder))
; Equation for PulseCore.Preorder.unit_history
;;; Fact-ids: Name PulseCore.Preorder.unit_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(320,4-320,16); use=PulseCore.Preorder.fst(320,4-320,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.unit_history @u0 @x1 @x2)
     (PulseCore.Preorder.Witnessed @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :pattern ((PulseCore.Preorder.unit_history @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.unit_history))
  :named equation_PulseCore.Preorder.unit_history))
; Equation for PulseCore.Preorder.vhist
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,4-217,9); use=PulseCore.Preorder.fst(217,4-217,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.vhist @u0 @x1 @x2)
     (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2))
    :pattern ((PulseCore.Preorder.vhist @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.vhist))
  :named equation_PulseCore.Preorder.vhist))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.length
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Prims.Nil @lb4)
        (BoxInt 0)
        (ite
         (is-Prims.Cons @lb4)
         (Prims.op_Addition
          (BoxInt 1)
          (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.length.fuel_instrumented))
; Equation for fuel-instrumented recursive function: PulseCore.Preorder.extends'
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
      (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
     (=
      (PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (Prims.l_or
       (Prims.eq2 @u1 (PulseCore.Preorder.hist @u1 @x2 @x3) @x4 @x5)
       (Prims.l_and
        (Prims.b2t (Prims.uu___is_Cons @u1 @x2 @x4))
        (PulseCore.Preorder.extends_.fuel_instrumented
         @u0
         @u1
         @x2
         @x3
         (Prims.__proj__Cons__item__tl @u1 @x2 @x4)
         @x5)))))
    :weight 0
    :pattern ((PulseCore.Preorder.extends_.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_PulseCore.Preorder.extends_.fuel_instrumented))
  :named equation_with_fuel_PulseCore.Preorder.extends_.fuel_instrumented))
; Equation for fuel-instrumented recursive function: PulseCore.Preorder.qhistory
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Prims.Nil @lb5)
        Prims.l_True
        (ite
         (and (is-Prims.Cons @lb5) (is-Prims.Nil (Prims.Cons_@tl @lb5)))
         Prims.l_True
         (ite
          (and (is-Prims.Cons @lb5) (is-Prims.Cons (Prims.Cons_@tl @lb5)))
          (Prims.l_and
           (ApplyTT (ApplyTT @x3 (Prims.Cons_@hd (Prims.Cons_@tl @lb5))) (Prims.Cons_@hd @lb5))
           (PulseCore.Preorder.qhistory.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            (Prims.Cons
             @u1
             @x2
             (Prims.Cons_@hd (Prims.Cons_@tl @lb5))
             (Prims.Cons_@tl (Prims.Cons_@tl @lb5)))))
          Tm_unit))))))
    :weight 0
    :pattern ((PulseCore.Preorder.qhistory.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named equation_with_fuel_PulseCore.Preorder.qhistory.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; fresh token
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe))
   (! (= 216 (Term_constr_id (PulseCore.Preorder.history@tok @u0)))
    :pattern ((PulseCore.Preorder.history@tok @u0))
    :qid fresh_token_PulseCore.Preorder.history@tok))
  :named fresh_token_PulseCore.Preorder.history@tok))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3))
     (and (is-FStar.PCM.Mkpcm @x1) (= @u2 (FStar.PCM.Mkpcm_@0 @x1)) (= @x3 (FStar.PCM.Mkpcm_@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm))
  :named fuel_guarded_inversion_FStar.PCM.pcm))
; inversion axiom
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3))
     (and
      (is-FStar.PCM.Mkpcm_ @x1)
      (= @u2 (FStar.PCM.Mkpcm__@0 @x1))
      (= @x3 (FStar.PCM.Mkpcm__@a @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.PCM.pcm_ @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.PCM.pcm_))
  :named fuel_guarded_inversion_FStar.PCM.pcm_))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7))
     (and
      (is-FStar.Pervasives.Native.Mktuple3 @x1)
      (= @u2 (FStar.Pervasives.Native.Mktuple3_@0 @x1))
      (= @u3 (FStar.Pervasives.Native.Mktuple3_@1 @x1))
      (= @u4 (FStar.Pervasives.Native.Mktuple3_@2 @x1))
      (= @x5 (FStar.Pervasives.Native.Mktuple3_@_a @x1))
      (= @x6 (FStar.Pervasives.Native.Mktuple3_@_b @x1))
      (= @x7 (FStar.Pervasives.Native.Mktuple3_@_c @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple3 @u2 @u3 @u4 @x5 @x6 @x7)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.tuple3))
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
; inversion axiom
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,5-281,12); use=PulseCore.Preorder.fst(281,5-281,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
     (or
      (and
       (is-PulseCore.Preorder.Witnessed @x1)
       (= @u2 (PulseCore.Preorder.Witnessed_@0 @x1))
       (= @x3 (PulseCore.Preorder.Witnessed_@a @x1))
       (= @x4 (PulseCore.Preorder.Witnessed_@p @x1)))
      (and
       (is-PulseCore.Preorder.Current @x1)
       (= @u2 (PulseCore.Preorder.Current_@0 @x1))
       (= @x3 (PulseCore.Preorder.Current_@a @x1))
       (= @x4 (PulseCore.Preorder.Current_@p @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (PulseCore.Preorder.history @u2 @x3 @x4)))
    :qid fuel_guarded_inversion_PulseCore.Preorder.history))
  :named fuel_guarded_inversion_PulseCore.Preorder.history))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0)
     (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__composable))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm___item__op@tok @u0)
     (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm___item__op))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0)
     (Tm_arrow_332060865f066facd747a5d9fce4066e @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__refine))
; function token typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named function_token_typing_FStar.Real.real))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named function_token_typing_PulseCore.FractionalPermission.perm))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.extends@tok @u0) (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0))
    :pattern ((PulseCore.Preorder.extends@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.extends))
  :named function_token_typing_PulseCore.Preorder.extends))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.extends_@tok @u0) (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0))
    :pattern ((PulseCore.Preorder.extends_@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.extends_))
  :named function_token_typing_PulseCore.Preorder.extends_))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(296,4-296,22); use=PulseCore.Preorder.fst(296,4-296,22)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Preorder.history_composable@tok @u0)
     (Tm_arrow_993c5365849cc06f297732ecbae4fbb8 @u0))
    :pattern ((PulseCore.Preorder.history_composable@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.history_composable))
  :named function_token_typing_PulseCore.Preorder.history_composable))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(309,4-309,19); use=PulseCore.Preorder.fst(309,4-309,19)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Preorder.history_compose@tok @u0)
     (Tm_arrow_6e574c917c0a02a3157e13edf9672c58 @u0))
    :pattern ((PulseCore.Preorder.history_compose@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.history_compose))
  :named function_token_typing_PulseCore.Preorder.history_compose))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Preorder.p_composable@tok @u0)
     (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0))
    :pattern ((PulseCore.Preorder.p_composable@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.p_composable))
  :named function_token_typing_PulseCore.Preorder.p_composable))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.p_op@tok @u0) (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0))
    :pattern ((PulseCore.Preorder.p_op@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.p_op))
  :named function_token_typing_PulseCore.Preorder.p_op))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(383,4-383,24); use=PulseCore.Preorder.fst(383,4-383,24)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Preorder.pcm_history_preorder@tok @u0)
     (Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90 @u0))
    :pattern ((PulseCore.Preorder.pcm_history_preorder@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.pcm_history_preorder))
  :named function_token_typing_PulseCore.Preorder.pcm_history_preorder))
; haseq for Tm_refine_008234c63858379db49cc5ea2545247b
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_008234c63858379db49cc5ea2545247b))
  :named haseqTm_refine_008234c63858379db49cc5ea2545247b))
; haseq for Tm_refine_0c9cc7066f159da9f2304f36bc009670
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
; haseq for Tm_refine_1817f777d5994383ef13cd5575240364
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2))))
    :qid haseqTm_refine_1817f777d5994383ef13cd5575240364))
  :named haseqTm_refine_1817f777d5994383ef13cd5575240364))
; haseq for Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(309,43-309,85); use=PulseCore.Preorder.fst(309,43-309,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_237f8d9ec9a9753dc0b6ef2de395c36b))
  :named haseqTm_refine_237f8d9ec9a9753dc0b6ef2de395c36b))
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
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_588475a4f32aab63f8300c00cddd4868
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_588475a4f32aab63f8300c00cddd4868))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_588475a4f32aab63f8300c00cddd4868))
; haseq for Tm_refine_6f7ed314c16302398e68803a14017f08
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1))))
    :qid haseqTm_refine_6f7ed314c16302398e68803a14017f08))
  :named haseqTm_refine_6f7ed314c16302398e68803a14017f08))
; haseq for Tm_refine_8157fde0532d9ef693c74298825c2165
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8157fde0532d9ef693c74298825c2165))
  :named haseqTm_refine_8157fde0532d9ef693c74298825c2165))
; haseq for Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,50-130,80); use=PulseCore.Preorder.fst(130,50-130,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
  :named haseqTm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,59); use=PulseCore.Preorder.fst(217,42-217,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2))))
    :qid haseqTm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
  :named haseqTm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
; haseq for Tm_refine_b12092c65c1c48799fb8f0642b431935
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
  :named haseqTm_refine_b12092c65c1c48799fb8f0642b431935))
; haseq for Tm_refine_b36aec17ab518ffeb2440b8fbbd36093
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named haseqTm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; haseq for Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named haseqTm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; haseq for Tm_refine_b8db5a672f5081a8d8af76d8f5919128
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named haseqTm_refine_b8db5a672f5081a8d8af76d8f5919128))
; haseq for Tm_refine_bda0467d3cd9f0c6146626736bff2d1a
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named haseqTm_refine_bda0467d3cd9f0c6146626736bff2d1a))
; haseq for Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))))
    :qid haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named haseqTm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; haseq for Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Preorder.relation @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1))))
    :qid haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named haseqTm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
; haseq for Tm_refine_e4bacacd37ffee86dbfec609a586dee4
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named haseqTm_refine_e4bacacd37ffee86dbfec609a586dee4))
; haseq for Tm_refine_e999f29571cb29862018b18f47c1eeaf
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named haseqTm_refine_e999f29571cb29862018b18f47c1eeaf))
; haseq for Tm_refine_f001a15dbb3398df80eb881866d70917
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-94,63); use=PulseCore.Preorder.fst(94,41-94,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2))))
    :qid haseqTm_refine_f001a15dbb3398df80eb881866d70917))
  :named haseqTm_refine_f001a15dbb3398df80eb881866d70917))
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
; haseq for Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named haseqTm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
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
; interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0)
     (ApplyTT (ApplyTT @x3 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named interpretation_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; interpretation_Tm_abs_2bb584767ab55cd1adac99661e3bf03e
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(380,21-380,25); use=PulseCore.Preorder.fst(380,21-380,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_2bb584767ab55cd1adac99661e3bf03e @u1 @x2 @x3) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_2bb584767ab55cd1adac99661e3bf03e @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_2bb584767ab55cd1adac99661e3bf03e))
  :named interpretation_Tm_abs_2bb584767ab55cd1adac99661e3bf03e))
; interpretation_Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,48-37,49); use=PulseCore.Preorder.fst(36,48-37,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1 @x2 @u1 @x3 @x4 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba))
  :named interpretation_Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba))
; interpretation_Tm_abs_5fa10f0f276cff829eebea92291b7a59
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(127,15-127,41); use=PulseCore.Preorder.fst(127,15-127,41)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u2 @x3 @x4) @x0) @x1)
     (Prims.l_or
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4) @x0) @x1)
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4) @x1) @x0)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
  :named interpretation_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
; interpretation_Tm_abs_676eed8bbb7d02041908c16ec3dd7843
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(376,21-376,23); use=PulseCore.Preorder.fst(376,21-376,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_676eed8bbb7d02041908c16ec3dd7843 @u2 @x3 @x4) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_676eed8bbb7d02041908c16ec3dd7843 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_676eed8bbb7d02041908c16ec3dd7843))
  :named interpretation_Tm_abs_676eed8bbb7d02041908c16ec3dd7843))
; interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named interpretation_Tm_abs_a554333e41fe09d0a618a331aa416c78))
; interpretation_Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,48-37,49); use=PulseCore.Preorder.fst(36,48-37,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x1) @x3) @x0)
      (Prims.l_imp
       (FStar.PCM.compatible @u2 @x1 @x3 @x4 @x0)
       (ApplyTT (ApplyTT @x5 @x0) (ApplyTT @x6 @x0)))))
    :pattern ((ApplyTT (Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1))
  :named interpretation_Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1))
; interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named interpretation_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; interpretation_Tm_abs_d414ac47f898e6d572d39799778bcd7f
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(299,4-307,22); use=PulseCore.Preorder.fst(299,4-307,22)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_d414ac47f898e6d572d39799778bcd7f @u2 @x3 @x4) @x0) @x1)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (PulseCore.Preorder.history @u2 @x3 @x4)
          (PulseCore.Preorder.history @u2 @x3 @x4)
          @x0
          @x1)))
      (ite
       (and
        (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
        (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u2) @x3) @x4)
         (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
       (ite
        (and
         (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
         (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (ite
         (and
          (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
          (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
           (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (ite
          (and
           (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
           (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
          (Prims.l_and
           (Prims.eq2
            @u2
            (PulseCore.Preorder.vhist @u2 @x3 @x4)
            (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
            (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
           (FStar.Real.op_Less_Equals_Dot
            (FStar.Real.op_Plus_Dot
             (PulseCore.Preorder.Current_@f (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
             (PulseCore.Preorder.Current_@f (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
            (FStar.Real.one Dummy_value)))
          Tm_unit))))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_d414ac47f898e6d572d39799778bcd7f @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_d414ac47f898e6d572d39799778bcd7f))
  :named interpretation_Tm_abs_d414ac47f898e6d572d39799778bcd7f))
; interpretation_Tm_abs_da3949bbae6a9c95316e14df5c83b6bf
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(385,4-390,23); use=PulseCore.Preorder.fst(385,4-390,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_da3949bbae6a9c95316e14df5c83b6bf @u2 @x3 @x4) @x0) @x1)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (PulseCore.Preorder.history @u2 @x3 @x4)
          (PulseCore.Preorder.history @u2 @x3 @x4)
          @x0
          @x1)))
      (ite
       (and
        (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
        (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
         (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
       (ite
        (and
         (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
         (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (ite
         (and
          (is-PulseCore.Preorder.Witnessed (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
          (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
           (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
          (PulseCore.Preorder.Witnessed_@_0 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (ite
          (and
           (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
           (is-PulseCore.Preorder.Current (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
          (ApplyTT
           (ApplyTT
            (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
            (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
           (PulseCore.Preorder.Current_@h (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          Tm_unit))))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_da3949bbae6a9c95316e14df5c83b6bf @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_da3949bbae6a9c95316e14df5c83b6bf))
  :named interpretation_Tm_abs_da3949bbae6a9c95316e14df5c83b6bf))
; interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.l_and (ApplyTT (ApplyTT @x3 @x4) @x5) (ApplyTT (ApplyTT @x3 @x5) @x0))
      (ApplyTT (ApplyTT @x3 @x4) @x0)))
    :pattern ((ApplyTT (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named interpretation_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named interpretation_Tm_abs_e0f4762bfbd4803896d91b951f187426))
; interpretation_Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,17-37,49); use=PulseCore.Preorder.fst(36,17-37,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_Forall
      @u2
      (FStar.PCM.frame_preserving_upd @u2 @x1 @x3 @x4 @x0)
      (Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba @u2 @x1 @x3 @x4 @x0 @x5)))
    :pattern ((ApplyTT (Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21))
  :named interpretation_Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21))
; interpretation_Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,9-37,49); use=PulseCore.Preorder.fst(36,9-37,49)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21 @x1 @u2 @x3 @x0 @x4)))
    :pattern ((ApplyTT (Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63))
  :named interpretation_Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63))
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm@tok @u0))
     :pattern ((FStar.PCM.pcm@tok @u0))
     :qid kinding_FStar.PCM.pcm@tok))
   ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm @u0 @x1))
     :qid kinding_FStar.PCM.pcm@tok.1)))
  :named kinding_FStar.PCM.pcm@tok))
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (and
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.PCM.pcm_@tok @u0))
     :pattern ((FStar.PCM.pcm_@tok @u0))
     :qid kinding_FStar.PCM.pcm_@tok))
   ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.pcm_ @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.PCM.pcm_ @u0 @x1))
     :qid kinding_FStar.PCM.pcm_@tok.1)))
  :named kinding_FStar.PCM.pcm_@tok))
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :pattern ((ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.1))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
    (! (IsTotFun (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.2))
   ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
   (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and (HasType @x3 (Tm_type @u0)) (HasType @x4 (Tm_type @u1)) (HasType @x5 (Tm_type @u2)))
      (HasType
       (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)
       (Tm_type (U_max (U_max @u0 @u2) @u1))))
     :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
     :qid kinding_FStar.Pervasives.Native.tuple3@tok.3)))
  :named kinding_FStar.Pervasives.Native.tuple3@tok))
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
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! (and
   ;; def=PulseCore.Preorder.fst(281,5-281,12); use=PulseCore.Preorder.fst(281,5-281,12)
   (forall ((@u0 Universe))
    (! (IsTotFun (PulseCore.Preorder.history@tok @u0))
     :pattern ((PulseCore.Preorder.history@tok @u0))
     :qid kinding_PulseCore.Preorder.history@tok))
   ;; def=PulseCore.Preorder.fst(281,5-281,12); use=PulseCore.Preorder.fst(281,5-281,12)
   (forall ((@u0 Universe) (@x1 Term))
    (! (IsTotFun (ApplyTT (PulseCore.Preorder.history@tok @u0) @x1))
     :pattern ((ApplyTT (PulseCore.Preorder.history@tok @u0) @x1))
     :qid kinding_PulseCore.Preorder.history@tok.1))
   ;; def=PulseCore.Preorder.fst(281,5-281,12); use=PulseCore.Preorder.fst(281,5-281,12)
   (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
    (! (implies
      (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
      (HasType (PulseCore.Preorder.history @u0 @x1 @x2) (Tm_type @u0)))
     :pattern ((PulseCore.Preorder.history @u0 @x1 @x2))
     :qid kinding_PulseCore.Preorder.history@tok.2)))
  :named kinding_PulseCore.Preorder.history@tok))
; kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
  :named kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
; kinding_Tm_arrow_30e5b05cda0fbfd4708e6e5739881621
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,20-36,46); use=PulseCore.Preorder.fst(36,17-36,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_30e5b05cda0fbfd4708e6e5739881621 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_30e5b05cda0fbfd4708e6e5739881621 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid kinding_Tm_arrow_30e5b05cda0fbfd4708e6e5739881621))
  :named kinding_Tm_arrow_30e5b05cda0fbfd4708e6e5739881621))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
  :named kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
; kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,18-47,48); use=FStar.PCM.fst(42,4-47,48)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
  :named kinding_Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d))
; kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,18-65,27); use=FStar.PCM.fst(63,4-65,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
  :named kinding_Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e))
; kinding_Tm_arrow_6e574c917c0a02a3157e13edf9672c58
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,16-310,15); use=PulseCore.Preorder.fst(309,21-310,15)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_6e574c917c0a02a3157e13edf9672c58 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_6e574c917c0a02a3157e13edf9672c58 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_6e574c917c0a02a3157e13edf9672c58))
  :named kinding_Tm_arrow_6e574c917c0a02a3157e13edf9672c58))
; kinding_Tm_arrow_8bfc7956475513eba3ab6a499476ffe7
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(297,11-297,24); use=PulseCore.Preorder.fst(371,2-380,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_8bfc7956475513eba3ab6a499476ffe7))
  :named kinding_Tm_arrow_8bfc7956475513eba3ab6a499476ffe7))
; kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
  :named kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
; kinding_Tm_arrow_993c5365849cc06f297732ecbae4fbb8
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,16-297,24); use=PulseCore.Preorder.fst(296,24-297,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_993c5365849cc06f297732ecbae4fbb8 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_993c5365849cc06f297732ecbae4fbb8 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_993c5365849cc06f297732ecbae4fbb8))
  :named kinding_Tm_arrow_993c5365849cc06f297732ecbae4fbb8))
; kinding_Tm_arrow_a888148f8d611d39df3725b7d2673ca6
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(297,11-297,24); use=PulseCore.Preorder.fst(297,11-297,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_a888148f8d611d39df3725b7d2673ca6 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a888148f8d611d39df3725b7d2673ca6 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a888148f8d611d39df3725b7d2673ca6))
  :named kinding_Tm_arrow_a888148f8d611d39df3725b7d2673ca6))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
; kinding_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,16-383,55); use=PulseCore.Preorder.fst(383,26-383,55)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90))
  :named kinding_Tm_arrow_b7312368f0e38f9e2e3a515ec5166d90))
; kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
  :named kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
; kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-29,22); use=FStar.PCM.fst(28,5-29,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c71e8e57f344346f459228466fb8d275 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
  :named kinding_Tm_arrow_c71e8e57f344346f459228466fb8d275))
; kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(28,11-30,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
  :named kinding_Tm_arrow_da5936f5874c2d80cb185c7556127efb))
; kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,22-38,32); use=FStar.PCM.fst(36,4-38,32)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
  :named kinding_Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d))
; kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,18-59,46); use=FStar.PCM.fst(52,4-59,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e14da214a54226494910be7e049c0cf9 @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
  :named kinding_Tm_arrow_e14da214a54226494910be7e049c0cf9))
; kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
; kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_e64b5bb03c41d368188b20cb09670a72 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
  :named kinding_Tm_arrow_e64b5bb03c41d368188b20cb09670a72))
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
; kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
  :named kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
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
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(28,2-28,60); use=FStar.Preorder.fst(28,2-28,60)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x3 @x1)
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
         (Valid
          ;; def=FStar.Preorder.fst(28,29-28,36); use=FStar.Preorder.fst(28,29-28,36)
          (ApplyTT (ApplyTT @x2 @x3) @x4))
         ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
         (Valid
          ;; def=FStar.Preorder.fst(28,40-28,47); use=FStar.Preorder.fst(28,40-28,47)
          (ApplyTT (ApplyTT @x2 @x4) @x5)))
        ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
        (Valid
         ;; def=FStar.Preorder.fst(28,53-28,60); use=FStar.Preorder.fst(28,53-28,60)
         (ApplyTT (ApplyTT @x2 @x3) @x5)))
       :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x1 @u0 @x2))))
    :qid l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
  :named l_quant_interp_024cbaf4b1d0dae752d50a3c76fdca93))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2)))
     ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
        (Valid
         ;; def=FStar.Preorder.fst(25,16-25,23); use=FStar.Preorder.fst(25,16-25,23)
         (ApplyTT (ApplyTT @x2 @x3) @x3)))
       :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x1 @u0 @x2))))
    :qid l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
  :named l_quant_interp_41b55f66936a3669e84b87fac0d30a92))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 @x1)
        ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
        (Valid
         ;; def=FStar.PCM.fst(93,4-93,26); use=FStar.PCM.fst(93,4-93,26)
         (FStar.PCM.composable @u0 @x1 @x2 @x3 @x5))
        ;; def=FStar.PCM.fst(93,30-93,49); use=FStar.PCM.fst(93,30-93,49)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x3) @x4))
       :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91.1)))
    :pattern
     ((Valid (Prims.l_Exists @u0 @x1 (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
  :named l_quant_interp_df6df40ca3308b5a7f817767e8aebc91))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,2-37,49); use=PulseCore.Preorder.fst(36,2-37,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 @x1 @u0 @x2 @x3)))
     ;; def=PulseCore.Preorder.fst(36,2-37,49); use=PulseCore.Preorder.fst(36,2-37,49)
     (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         (HasType @x6 (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x4 @x5))
         (HasType @x7 @x1)
         ;; def=PulseCore.Preorder.fst(37,4-37,14); use=PulseCore.Preorder.fst(37,4-37,14)
         (Valid
          ;; def=PulseCore.Preorder.fst(37,4-37,14); use=PulseCore.Preorder.fst(37,4-37,14)
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2) @x7))
         ;; def=PulseCore.Preorder.fst(37,19-37,35); use=PulseCore.Preorder.fst(37,19-37,35)
         (Valid
          ;; def=PulseCore.Preorder.fst(37,19-37,35); use=PulseCore.Preorder.fst(37,19-37,35)
          (FStar.PCM.compatible @u0 @x1 @x2 @x4 @x7)))
        ;; def=PulseCore.Preorder.fst(37,40-37,49); use=PulseCore.Preorder.fst(37,40-37,49)
        (Valid
         ;; def=PulseCore.Preorder.fst(37,40-37,49); use=PulseCore.Preorder.fst(37,40-37,49)
         (ApplyTT (ApplyTT @x3 @x7) (ApplyTT @x6 @x7))))
       :qid l_quant_interp_e0f94a066eb05eb88eacc0179a483bfa.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_e0f94a066eb05eb88eacc0179a483bfa))
  :named l_quant_interp_e0f94a066eb05eb88eacc0179a483bfa))
; Lemma: PulseCore.Preorder.extends_disjunction
;;; Fact-ids: Name PulseCore.Preorder.extends_disjunction; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x5 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(175,11-175,24); use=PulseCore.Preorder.fst(175,11-175,24)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,11-175,24); use=PulseCore.Preorder.fst(175,11-175,24)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x3))
      ;; def=PulseCore.Preorder.fst(175,28-175,41); use=PulseCore.Preorder.fst(175,28-175,41)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,28-175,41); use=PulseCore.Preorder.fst(175,28-175,41)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x4)))
     ;; def=PulseCore.Preorder.fst(175,46-175,76); use=PulseCore.Preorder.fst(175,46-175,76)
     (or
      ;; def=PulseCore.Preorder.fst(175,46-175,59); use=PulseCore.Preorder.fst(175,46-175,59)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,46-175,59); use=PulseCore.Preorder.fst(175,46-175,59)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
      ;; def=PulseCore.Preorder.fst(175,63-175,76); use=PulseCore.Preorder.fst(175,63-175,76)
      (Valid
       ;; def=PulseCore.Preorder.fst(175,63-175,76); use=PulseCore.Preorder.fst(175,63-175,76)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x4) @x3))))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x3)
      (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x5) @x4))
    :qid lemma_PulseCore.Preorder.extends_disjunction))
  :named lemma_PulseCore.Preorder.extends_disjunction))
; Lemma: PulseCore.Preorder.extends_length_eq
;;; Fact-ids: Name PulseCore.Preorder.extends_length_eq; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(116,20-116,33); use=PulseCore.Preorder.fst(116,20-116,33)
      (Valid
       ;; def=PulseCore.Preorder.fst(116,20-116,33); use=PulseCore.Preorder.fst(116,20-116,33)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4)))
     ;; def=PulseCore.Preorder.fst(116,38-116,75); use=PulseCore.Preorder.fst(116,38-116,75)
     (or
      ;; def=PulseCore.Preorder.fst(116,38-116,46); use=PulseCore.Preorder.fst(116,38-116,46)
      (= @x3 @x4)
      ;; def=PulseCore.Preorder.fst(116,50-116,75); use=PulseCore.Preorder.fst(116,50-116,75)
      (>
       (BoxInt_proj_0 (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x3))
       (BoxInt_proj_0 (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x4)))))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
    :qid lemma_PulseCore.Preorder.extends_length_eq))
  :named lemma_PulseCore.Preorder.extends_length_eq))
; Lemma: PulseCore.Preorder.extends_related_head
;;; Fact-ids: Name PulseCore.Preorder.extends_related_head; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(186,6-186,19); use=PulseCore.Preorder.fst(186,6-186,19)
      (Valid
       ;; def=PulseCore.Preorder.fst(186,6-186,19); use=PulseCore.Preorder.fst(186,6-186,19)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
      ;; def=PulseCore.Preorder.fst(187,6-187,13); use=PulseCore.Preorder.fst(187,6-187,13)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u0 @x1 @x3))
      ;; def=PulseCore.Preorder.fst(188,6-188,13); use=PulseCore.Preorder.fst(188,6-188,13)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u0 @x1 @x4)))
     ;; def=PulseCore.Preorder.fst(188,18-188,43); use=PulseCore.Preorder.fst(188,18-188,43)
     (Valid
      ;; def=PulseCore.Preorder.fst(188,18-188,43); use=PulseCore.Preorder.fst(188,18-188,43)
      (ApplyTT
       (ApplyTT @x2 (Prims.__proj__Cons__item__hd @u0 @x1 @x4))
       (Prims.__proj__Cons__item__hd @u0 @x1 @x3))))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2) @x3) @x4))
    :qid lemma_PulseCore.Preorder.extends_related_head))
  :named lemma_PulseCore.Preorder.extends_related_head))
; Lemma: PulseCore.Preorder.extends_trans
;;; Fact-ids: Name PulseCore.Preorder.extends_trans; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x5 (PulseCore.Preorder.hist @u0 @x1 @x2))
      ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(102,11-102,25)
      (Valid
       ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(102,11-102,25)
       (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(102,29-102,43)
      (Valid
       ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(102,29-102,43)
       (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x4 @x5)))
     ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(102,48-102,62)
     (Valid
      ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(102,48-102,62)
      (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x5)))
    :pattern
     ((PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x3 @x4)
      (PulseCore.Preorder.extends_.fuel_instrumented ZFuel @u0 @x1 @x2 @x4 @x5))
    :qid lemma_PulseCore.Preorder.extends_trans))
  :named lemma_PulseCore.Preorder.extends_trans))
; Lemma: PulseCore.Preorder.p_op_extends
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3)))
     ;; def=PulseCore.Preorder.fst(139,19-141,57); use=PulseCore.Preorder.fst(139,19-141,57)
     (and
      ;; def=PulseCore.Preorder.fst(139,20-139,42); use=PulseCore.Preorder.fst(139,20-139,42)
      (Valid
       ;; def=PulseCore.Preorder.fst(139,20-139,42); use=PulseCore.Preorder.fst(139,20-139,42)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2)
         (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
        @x3))
      ;; def=PulseCore.Preorder.fst(140,20-140,42); use=PulseCore.Preorder.fst(140,20-140,42)
      (Valid
       ;; def=PulseCore.Preorder.fst(140,20-140,42); use=PulseCore.Preorder.fst(140,20-140,42)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2)
         (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
        @x4))
      ;; def=PulseCore.Preorder.fst(141,20-141,56); use=PulseCore.Preorder.fst(141,20-141,56)
      (or
       ;; def=PulseCore.Preorder.fst(141,21-141,36); use=PulseCore.Preorder.fst(141,21-141,36)
       (= (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4) @x3)
       ;; def=PulseCore.Preorder.fst(141,40-141,55); use=PulseCore.Preorder.fst(141,40-141,55)
       (= (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4) @x4))))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid lemma_PulseCore.Preorder.p_op_extends))
  :named lemma_PulseCore.Preorder.p_op_extends))
; Lemma: PulseCore.Preorder.p_op_nil
;;; Fact-ids: Name PulseCore.Preorder.p_op_nil; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2)))
     ;; def=PulseCore.Preorder.fst(148,19-148,60); use=PulseCore.Preorder.fst(148,19-148,60)
     (and
      ;; def=PulseCore.Preorder.fst(148,20-148,39); use=PulseCore.Preorder.fst(148,20-148,39)
      (Valid
       ;; def=PulseCore.Preorder.fst(148,20-148,39); use=PulseCore.Preorder.fst(148,20-148,39)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2) @x3)
        (Prims.Nil @u0 @x1)))
      ;; def=PulseCore.Preorder.fst(148,43-148,59); use=PulseCore.Preorder.fst(148,43-148,59)
      (= (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 (Prims.Nil @u0 @x1)) @x3)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2) @x3)
       (Prims.Nil @u0 @x1)))
    :qid lemma_PulseCore.Preorder.p_op_nil))
  :named lemma_PulseCore.Preorder.p_op_nil))
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Valid (FStar.Real.op_Greater_Dot @x0 @x1)) (> (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Greater_Dot))
  :named primitive_FStar.Real.op_Greater_Dot))
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Valid (FStar.Real.op_Less_Equals_Dot @x0 @x1))
     (<= (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Less_Equals_Dot))
  :named primitive_FStar.Real.op_Less_Equals_Dot))
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Real.op_Plus_Dot @x0 @x1) (BoxReal (+ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1))))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Plus_Dot))
  :named primitive_FStar.Real.op_Plus_Dot))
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
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.Mkpcm_@p @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@p))
  :named proj_equation_FStar.PCM.Mkpcm_@p))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.Mkpcm__@composable @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@composable))
  :named proj_equation_FStar.PCM.Mkpcm__@composable))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) (FStar.PCM.Mkpcm__@one @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@one))
  :named proj_equation_FStar.PCM.Mkpcm__@one))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2) (FStar.PCM.Mkpcm__@op @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@op))
  :named proj_equation_FStar.PCM.Mkpcm__@op))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_1 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_1))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_2 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_2))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6)
     (FStar.Pervasives.Native.Mktuple3_@_3 @x6))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid proj_equation_FStar.Pervasives.Native.Mktuple3_@_3))
  :named proj_equation_FStar.Pervasives.Native.Mktuple3_@_3))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__hd @u0 @x1 @x2) (Prims.Cons_@hd @x2))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@hd))
  :named proj_equation_Prims.Cons_@hd))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.Cons_@tl @x2))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@tl))
  :named proj_equation_Prims.Cons_@tl))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@0 (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @u0)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@0))
  :named projection_inverse_FStar.PCM.Mkpcm_@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@a (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x1)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@a))
  :named projection_inverse_FStar.PCM.Mkpcm_@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x4)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@assoc_r (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x5)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
  :named projection_inverse_FStar.PCM.Mkpcm_@assoc_r))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@comm (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x3)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@comm))
  :named projection_inverse_FStar.PCM.Mkpcm_@comm))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@is_unit (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x6)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@is_unit))
  :named projection_inverse_FStar.PCM.Mkpcm_@is_unit))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@p (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x2)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@p))
  :named projection_inverse_FStar.PCM.Mkpcm_@p))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= (FStar.PCM.Mkpcm_@refine (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)) @x7)
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid projection_inverse_FStar.PCM.Mkpcm_@refine))
  :named projection_inverse_FStar.PCM.Mkpcm_@refine))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@0 (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@0))
  :named projection_inverse_FStar.PCM.Mkpcm__@0))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@a (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@a))
  :named projection_inverse_FStar.PCM.Mkpcm__@a))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@composable (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@composable))
  :named projection_inverse_FStar.PCM.Mkpcm__@composable))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@one (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@one))
  :named projection_inverse_FStar.PCM.Mkpcm__@one))
; Projection inverse
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.PCM.Mkpcm__@op (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.PCM.Mkpcm__@op))
  :named projection_inverse_FStar.PCM.Mkpcm__@op))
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
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@0
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_3
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_a
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_b
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_c
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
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
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.Preorder.Current_@0 (PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.Preorder.Current_@0))
  :named projection_inverse_PulseCore.Preorder.Current_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.Preorder.Current_@a (PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.Preorder.Current_@a))
  :named projection_inverse_PulseCore.Preorder.Current_@a))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.Preorder.Current_@f (PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.Preorder.Current_@f))
  :named projection_inverse_PulseCore.Preorder.Current_@f))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.Preorder.Current_@h (PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.Preorder.Current_@h))
  :named projection_inverse_PulseCore.Preorder.Current_@h))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (PulseCore.Preorder.Current_@p (PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((PulseCore.Preorder.Current @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_PulseCore.Preorder.Current_@p))
  :named projection_inverse_PulseCore.Preorder.Current_@p))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Preorder.Witnessed_@0 (PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3)) @u0)
    :pattern ((PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Preorder.Witnessed_@0))
  :named projection_inverse_PulseCore.Preorder.Witnessed_@0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Preorder.Witnessed_@_0 (PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3)) @x3)
    :pattern ((PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Preorder.Witnessed_@_0))
  :named projection_inverse_PulseCore.Preorder.Witnessed_@_0))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Preorder.Witnessed_@a (PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3)) @x1)
    :pattern ((PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Preorder.Witnessed_@a))
  :named projection_inverse_PulseCore.Preorder.Witnessed_@a))
; Projection inverse
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Preorder.Witnessed_@p (PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3)) @x2)
    :pattern ((PulseCore.Preorder.Witnessed @u0 @x1 @x2 @x3))
    :qid projection_inverse_PulseCore.Preorder.Witnessed_@p))
  :named projection_inverse_PulseCore.Preorder.Witnessed_@p))
; real inversion
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Real.real) (is-BoxReal @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Real.real))
    :qid real_inversion))
  :named real_inversion))
; real typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (forall ((@u0 Real))
   (! (HasType (BoxReal @u0) FStar.Real.real) :pattern ((BoxReal @u0)) :qid real_typing))
  :named real_typing))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(56,2-59,46)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(56,2-56,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
           (Valid
            ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(56,2-56,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6)))
           ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.PCM.fst(56,2-56,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
              @x6))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x7)
               @x5))
             @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(56,2-59,46)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_008234c63858379db49cc5ea2545247b @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_interpretation_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
      (Valid
       ;; def=FStar.Ghost.fsti(133,27-133,34); use=FStar.Ghost.fsti(133,27-133,34)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
      (Valid
       ;; def=Prims.fst(633,17-633,20); use=Prims.fst(633,17-633,20)
       (ApplyTT @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1817f777d5994383ef13cd5575240364 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_interpretation_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(309,43-309,85); use=PulseCore.Preorder.fst(309,43-309,85)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(309,59-309,83); use=PulseCore.Preorder.fst(309,59-309,83)
      (Valid
       ;; def=PulseCore.Preorder.fst(309,59-309,83); use=PulseCore.Preorder.fst(309,59-309,83)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.history_composable@tok @u2) @x3) @x4) @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b))
  :named refinement_interpretation_Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! ;; def=PulseCore.FractionalPermission.fst(34,20-34,40); use=PulseCore.FractionalPermission.fst(34,20-34,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
      (Valid
       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.FractionalPermission.fst(34,29-34,38)
       (FStar.Real.op_Greater_Dot @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_588475a4f32aab63f8300c00cddd4868))
    :qid refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
  :named refinement_interpretation_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement_interpretation
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x3 @u2))
      ;; def=Prims.fst(632,63-632,76); use=Prims.fst(632,63-632,76)
      (exists ((@x4 Term))
       (! (and
         (HasType @x4 @x3)
         ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
         (Valid
          ;; def=Prims.fst(632,73-632,76); use=Prims.fst(632,73-632,76)
          (ApplyTT @x1 @x4)))
        :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_interpretation_Tm_refine_6f7ed314c16302398e68803a14017f08))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8157fde0532d9ef693c74298825c2165 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_interpretation_Tm_refine_8157fde0532d9ef693c74298825c2165))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,50-130,80); use=PulseCore.Preorder.fst(130,50-130,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(130,60-130,78); use=PulseCore.Preorder.fst(130,60-130,78)
      (Valid
       ;; def=PulseCore.Preorder.fst(130,60-130,78); use=PulseCore.Preorder.fst(130,60-130,78)
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u2) @x3) @x4) @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
  :named refinement_interpretation_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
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
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,59); use=PulseCore.Preorder.fst(217,42-217,59)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(217,51-217,58)
      (BoxBool_proj_0 (Prims.uu___is_Cons @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
  :named refinement_interpretation_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(64,2-65,27)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(64,2-64,7)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 Prims.unit)
           ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
           (Valid
            ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(64,2-64,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4)))
           ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(64,2-64,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (FStar.PCM.__proj__Mkpcm___item__one @u2 @x3 @x4))
            @x5))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(64,2-65,27)
           (= @x6 @x1)))
         :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_interpretation_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(54,7-54,23)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x6))
      ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(55,7-55,32)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
          @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_interpretation_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_interpretation_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(38,4-38,32)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(38,4-38,9)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(38,4-38,9)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             @x6)
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
             @x5)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(38,4-38,32)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_interpretation_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(161,4-163,53)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x6))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(162,7-163,52)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
           (FStar.PCM.composable @u2 @x3 @x4 @x5 @x8))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(163,7-163,52)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(163,8-163,25)
           (= (FStar.PCM.op @u2 @x3 @x4 @x6 @x8) @x7)
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(163,30-163,51)
           (= (FStar.PCM.op @u2 @x3 @x4 @x5 @x8) @x1))))
        :pattern ((FStar.PCM.composable @u2 @x3 @x4 @x6 @x8))
        :qid refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named refinement_interpretation_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x3 @u2))
      ;; def=FStar.PCM.fst(24,48-24,78); use=FStar.PCM.fst(24,48-24,78)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x3) (HasType @x5 @x3))
         ;; def=FStar.PCM.fst(24,61-24,77); use=FStar.PCM.fst(24,61-24,77)
         (iff
          ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
          (Valid
           ;; def=FStar.PCM.fst(24,61-24,66); use=FStar.PCM.fst(24,61-24,66)
           (ApplyTT (ApplyTT @x1 @x4) @x5))
          ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
          (Valid
           ;; def=FStar.PCM.fst(24,72-24,77); use=FStar.PCM.fst(24,72-24,77)
           (ApplyTT (ApplyTT @x1 @x5) @x4))))
        :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_interpretation_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; refinement_interpretation
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Preorder.relation @u2 @x3))
      ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
      (Valid
       ;; def=FStar.Preorder.fst(33,40-33,56); use=FStar.Preorder.fst(33,40-33,56)
       (FStar.Preorder.preorder_rel @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_interpretation_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
      (Valid
       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(85,43-85,59)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_interpretation_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(44,6-44,22)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x5)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(44,26-44,51)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
         @x6)
        (ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_interpretation_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-94,63); use=PulseCore.Preorder.fst(94,41-94,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
      (Valid
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(94,50-94,62)
       (PulseCore.Preorder.qhistory @u2 @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f001a15dbb3398df80eb881866d70917 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f001a15dbb3398df80eb881866d70917))
  :named refinement_interpretation_Tm_refine_f001a15dbb3398df80eb881866d70917))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(45,2-47,48)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(45,2-45,7)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              @x5)
             @x6))
           ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
           (Valid
            ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(45,2-45,7)
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7))
           ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(45,2-45,7)
           (=
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x6)
              @x7))
            (ApplyTT
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4)
              (ApplyTT
               (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u2) @x3) @x4) @x5)
               @x6))
             @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(45,2-47,48)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_interpretation_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(56,2-59,46); use=FStar.PCM.fst(56,2-59,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_008234c63858379db49cc5ea2545247b @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
  :named refinement_kinding_Tm_refine_008234c63858379db49cc5ea2545247b))
; refinement kinding
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(633,9-633,23); use=Prims.fst(633,9-633,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
  :named refinement_kinding_Tm_refine_1817f777d5994383ef13cd5575240364))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(309,43-309,85); use=PulseCore.Preorder.fst(309,43-309,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b))
  :named refinement_kinding_Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b))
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
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType Tm_refine_588475a4f32aab63f8300c00cddd4868 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_588475a4f32aab63f8300c00cddd4868))
; refinement kinding
;;; Fact-ids: Name Prims.indefinite_description; Namespace Prims
(assert
 (! ;; def=Prims.fst(632,45-632,79); use=Prims.fst(632,45-632,79)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
  :named refinement_kinding_Tm_refine_6f7ed314c16302398e68803a14017f08))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,50-130,80); use=PulseCore.Preorder.fst(130,50-130,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
  :named refinement_kinding_Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,42-217,59); use=PulseCore.Preorder.fst(217,42-217,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
  :named refinement_kinding_Tm_refine_b0b2997d708899e152da1dc8e2b3e7d7))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(64,2-65,27); use=FStar.PCM.fst(64,2-65,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b12092c65c1c48799fb8f0642b431935 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
  :named refinement_kinding_Tm_refine_b12092c65c1c48799fb8f0642b431935))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=FStar.PCM.fst(54,2-55,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
  :named refinement_kinding_Tm_refine_b36aec17ab518ffeb2440b8fbbd36093))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(38,4-38,32); use=FStar.PCM.fst(38,4-38,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_b8db5a672f5081a8d8af76d8f5919128 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
  :named refinement_kinding_Tm_refine_b8db5a672f5081a8d8af76d8f5919128))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
  :named refinement_kinding_Tm_refine_bda0467d3cd9f0c6146626736bff2d1a))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; refinement kinding
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,25-33,57); use=FStar.Preorder.fst(33,25-33,57)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
  :named refinement_kinding_Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a))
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
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=FStar.PCM.fst(44,2-44,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_e999f29571cb29862018b18f47c1eeaf @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
  :named refinement_kinding_Tm_refine_e999f29571cb29862018b18f47c1eeaf))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-94,63); use=PulseCore.Preorder.fst(94,41-94,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f001a15dbb3398df80eb881866d70917))
  :named refinement_kinding_Tm_refine_f001a15dbb3398df80eb881866d70917))
; refinement kinding
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(45,2-47,48); use=FStar.PCM.fst(45,2-47,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
  :named refinement_kinding_Tm_refine_fa4ad31eafce5666c0ff5c3235fe22ca))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
      (FStar.PCM.pcm @u1 @x9))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.PCM.Mkpcm @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (FStar.PCM.pcm @u1 @x9)))
    :qid subterm_ordering_FStar.PCM.Mkpcm))
  :named subterm_ordering_FStar.PCM.Mkpcm))
; subterm ordering
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.PCM.Mkpcm_ @u1 @x2 @x3 @x4 @x5) (FStar.PCM.pcm_ @u1 @x6)))
    :qid subterm_ordering_FStar.PCM.Mkpcm_))
  :named subterm_ordering_FStar.PCM.Mkpcm_))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Fuel)
     (@u1 Universe)
     (@u2 Universe)
     (@u3 Universe)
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
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
      (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Mktuple3 @u1 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)
       (FStar.Pervasives.Native.tuple3 @u1 @u2 @u3 @x10 @x11 @x12)))
    :qid subterm_ordering_FStar.Pervasives.Native.Mktuple3))
  :named subterm_ordering_FStar.Pervasives.Native.Mktuple3))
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
; subterm ordering
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)
      (PulseCore.Preorder.history @u1 @x6 @x7))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Preorder.Current @u1 @x2 @x3 @x4 @x5)
       (PulseCore.Preorder.history @u1 @x6 @x7)))
    :qid subterm_ordering_PulseCore.Preorder.Current))
  :named subterm_ordering_PulseCore.Preorder.Current))
; subterm ordering
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (PulseCore.Preorder.Witnessed @u1 @x2 @x3 @x4)
      (PulseCore.Preorder.history @u1 @x5 @x6))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x4
       (PulseCore.Preorder.Witnessed @u1 @x2 @x3 @x4))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (PulseCore.Preorder.Witnessed @u1 @x2 @x3 @x4)
       (PulseCore.Preorder.history @u1 @x5 @x6)))
    :qid subterm_ordering_PulseCore.Preorder.Witnessed))
  :named subterm_ordering_PulseCore.Preorder.Witnessed))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
     (HasType (FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.length.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__composable))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op.1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm___item__op))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__refine))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm@tok @u0) @x1) (FStar.PCM.pcm @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm@tok))
  :named token_correspondence_FStar.PCM.pcm@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (FStar.PCM.pcm_@tok @u0) @x1) (FStar.PCM.pcm_ @u0 @x1))
    :pattern ((ApplyTT (FStar.PCM.pcm_@tok @u0) @x1))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid token_correspondence_FStar.PCM.pcm_@tok))
  :named token_correspondence_FStar.PCM.pcm_@tok))
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5)
     (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2) @x3) @x4) @x5))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid token_correspondence_FStar.Pervasives.Native.tuple3@tok))
  :named token_correspondence_FStar.Pervasives.Native.tuple3@tok))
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
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2)
       (PulseCore.Preorder.extends @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Preorder.extends.1))
    :pattern ((PulseCore.Preorder.extends@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.extends))
  :named token_correspondence_PulseCore.Preorder.extends))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4)
       (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Preorder.extends_.1))
    :pattern ((PulseCore.Preorder.extends_@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.extends_))
  :named token_correspondence_PulseCore.Preorder.extends_))
; Typing correspondence of token to term
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
      (HasType @x5 (PulseCore.Preorder.hist @u1 @x2 @x3)))
     (HasType (PulseCore.Preorder.extends_.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((PulseCore.Preorder.extends_.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
  :named token_correspondence_PulseCore.Preorder.extends_.fuel_instrumented))
; name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.history; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Witnessed; Namespace PulseCore.Preorder; Name PulseCore.Preorder.Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(281,5-281,12); use=PulseCore.Preorder.fst(281,5-281,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (PulseCore.Preorder.history@tok @u0) @x1) @x2)
     (PulseCore.Preorder.history @u0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.history@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.history @u0 @x1 @x2))
    :qid token_correspondence_PulseCore.Preorder.history@tok))
  :named token_correspondence_PulseCore.Preorder.history@tok))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(296,4-296,22); use=PulseCore.Preorder.fst(296,4-296,22)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(296,4-296,22); use=PulseCore.Preorder.fst(296,4-296,22)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Preorder.history_composable@tok @u0) @x1) @x2)
       (PulseCore.Preorder.history_composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.history_composable@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Preorder.history_composable @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Preorder.history_composable.1))
    :pattern ((PulseCore.Preorder.history_composable@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.history_composable))
  :named token_correspondence_PulseCore.Preorder.history_composable))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(309,4-309,19); use=PulseCore.Preorder.fst(309,4-309,19)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(309,4-309,19); use=PulseCore.Preorder.fst(309,4-309,19)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.history_compose@tok @u0) @x1) @x2) @x3)
        @x4)
       (PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.history_compose@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Preorder.history_compose.1))
    :pattern ((PulseCore.Preorder.history_compose@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.history_compose))
  :named token_correspondence_PulseCore.Preorder.history_compose))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2)
       (PulseCore.Preorder.p_composable @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Preorder.p_composable.1))
    :pattern ((PulseCore.Preorder.p_composable@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.p_composable))
  :named token_correspondence_PulseCore.Preorder.p_composable))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_op@tok @u0) @x1) @x2) @x3) @x4)
       (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_op@tok @u0) @x1) @x2) @x3) @x4))
      :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_PulseCore.Preorder.p_op.1))
    :pattern ((PulseCore.Preorder.p_op@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.p_op))
  :named token_correspondence_PulseCore.Preorder.p_op))
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(383,4-383,24); use=PulseCore.Preorder.fst(383,4-383,24)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(383,4-383,24); use=PulseCore.Preorder.fst(383,4-383,24)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Preorder.pcm_history_preorder@tok @u0) @x1) @x2)
       (PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.pcm_history_preorder@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Preorder.pcm_history_preorder.1))
    :pattern ((PulseCore.Preorder.pcm_history_preorder@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.pcm_history_preorder))
  :named token_correspondence_PulseCore.Preorder.pcm_history_preorder))
; Typing correspondence of token to term
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType (PulseCore.Preorder.qhistory.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.prop))
    :pattern ((PulseCore.Preorder.qhistory.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
  :named token_correspondence_PulseCore.Preorder.qhistory.fuel_instrumented))
; tot_fun_Tm_abs_676eed8bbb7d02041908c16ec3dd7843
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(376,21-376,23); use=PulseCore.Preorder.fst(376,21-376,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (IsTotFun (Tm_abs_676eed8bbb7d02041908c16ec3dd7843 @u0 @x1 @x2))
    :pattern ((Tm_abs_676eed8bbb7d02041908c16ec3dd7843 @u0 @x1 @x2))
    :qid tot_fun_Tm_abs_676eed8bbb7d02041908c16ec3dd7843))
  :named tot_fun_Tm_abs_676eed8bbb7d02041908c16ec3dd7843))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.IndefiniteDescription.indefinite_description_ghost; Namespace FStar.IndefiniteDescription
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,4-29,32); use=FStar.IndefiniteDescription.fsti(29,4-29,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_6f7ed314c16302398e68803a14017f08 @u0 @x1)))
     (HasType
      (FStar.IndefiniteDescription.indefinite_description_ghost @u0 @x1 @x2)
      (Tm_refine_1817f777d5994383ef13cd5575240364 @u0 @x2 @x1)))
    :pattern ((FStar.IndefiniteDescription.indefinite_description_ghost @u0 @x1 @x2))
    :qid typing_FStar.IndefiniteDescription.indefinite_description_ghost))
  :named typing_FStar.IndefiniteDescription.indefinite_description_ghost))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.length; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(74,8-74,14); use=FStar.List.Tot.Base.fst(74,8-74,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.List.Tot.Base.length @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.length))
  :named typing_FStar.List.Tot.Base.length))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(29,2-29,12); use=FStar.PCM.fst(29,2-29,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2) (FStar.PCM.symrel @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__composable))
  :named typing_FStar.PCM.__proj__Mkpcm___item__composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) @x1))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__one))
  :named typing_FStar.PCM.__proj__Mkpcm___item__one))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
      (Tm_arrow_da5936f5874c2d80cb185c7556127efb @x1 @u0 @x2)))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm___item__op))
  :named typing_FStar.PCM.__proj__Mkpcm___item__op))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__p; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(70,2-70,3); use=FStar.PCM.fst(70,2-70,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2) (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__p))
  :named typing_FStar.PCM.__proj__Mkpcm__item__p))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
      (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__refine))
  :named typing_FStar.PCM.__proj__Mkpcm__item__refine))
; free var typing
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(91,4-91,14); use=FStar.PCM.fst(91,4-91,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.compatible @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.compatible))
  :named typing_FStar.PCM.compatible))
; free var typing
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(82,4-82,14); use=FStar.PCM.fst(82,4-82,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.composable))
  :named typing_FStar.PCM.composable))
; free var typing
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(153,5-153,25); use=FStar.PCM.fst(153,5-153,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :pattern ((FStar.PCM.frame_preserving_upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.frame_preserving_upd))
  :named typing_FStar.PCM.frame_preserving_upd))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(41,4-41,15); use=FStar.PCM.fst(41,4-41,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_l @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_l @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_l))
  :named typing_FStar.PCM.lem_assoc_l))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(51,4-51,15); use=FStar.PCM.fst(51,4-51,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_assoc_r @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_assoc_r))
  :named typing_FStar.PCM.lem_assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(35,4-35,19); use=FStar.PCM.fst(35,4-35,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_commutative @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_commutative @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_commutative))
  :named typing_FStar.PCM.lem_commutative))
; free var typing
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(62,4-62,15); use=FStar.PCM.fst(62,4-62,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm_ @u0 @x1)))
     (HasType (FStar.PCM.lem_is_unit @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((FStar.PCM.lem_is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.lem_is_unit))
  :named typing_FStar.PCM.lem_is_unit))
; free var typing
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,4-85,6); use=FStar.PCM.fst(85,4-85,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3)))
     (HasType (FStar.PCM.op @u0 @x1 @x2 @x3 @x4) @x1))
    :pattern ((FStar.PCM.op @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.op))
  :named typing_FStar.PCM.op))
; free var typing
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,36-60,38); use=FStar.Pervasives.Native.fst(60,36-60,38)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x3))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___1 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___1))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,46-60,48); use=FStar.Pervasives.Native.fst(60,46-60,48)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x4))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___2 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___2))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple3__item___3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,56-60,58); use=FStar.Pervasives.Native.fst(60,56-60,58)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (Tm_type @u2))
      (HasType @x6 (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
     (HasType (FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6) @x5))
    :pattern ((FStar.Pervasives.Native.__proj__Mktuple3__item___3 @u0 @u1 @u2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
  :named typing_FStar.Pervasives.Native.__proj__Mktuple3__item___3))
; free var typing
;;; Fact-ids: Name FStar.Preorder.preorder; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(33,5-33,13); use=FStar.Preorder.fst(33,5-33,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.preorder @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.preorder @u0 @x1))
    :qid typing_FStar.Preorder.preorder))
  :named typing_FStar.Preorder.preorder))
; free var typing
;;; Fact-ids: Name FStar.Preorder.preorder_rel; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(30,4-30,16); use=FStar.Preorder.fst(30,4-30,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.preorder_rel @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.preorder_rel @u0 @x1 @x2))
    :qid typing_FStar.Preorder.preorder_rel))
  :named typing_FStar.Preorder.preorder_rel))
; free var typing
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(24,4-24,13); use=FStar.Preorder.fst(24,4-24,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.reflexive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.reflexive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.reflexive))
  :named typing_FStar.Preorder.reflexive))
; free var typing
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
; free var typing
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(27,4-27,14); use=FStar.Preorder.fst(27,4-27,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.relation @u0 @x1)))
     (HasType (FStar.Preorder.transitive @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.Preorder.transitive @u0 @x1 @x2))
    :qid typing_FStar.Preorder.transitive))
  :named typing_FStar.Preorder.transitive))
; free var typing
;;; Fact-ids: Name FStar.Real.one; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(48,4-48,7); use=FStar.Real.fsti(48,4-48,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Real.one @u0) FStar.Real.real)
    :pattern ((FStar.Real.one @u0))
    :qid typing_FStar.Real.one))
  :named typing_FStar.Real.one))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Greater_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(41,7-41,8); use=FStar.Real.fsti(41,7-41,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Greater_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Greater_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Greater_Dot))
  :named typing_FStar.Real.op_Greater_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Less_Equals_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(45,6-45,9); use=FStar.Real.fsti(45,6-45,9)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Less_Equals_Dot @x0 @x1) Prims.prop))
    :pattern ((FStar.Real.op_Less_Equals_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Less_Equals_Dot))
  :named typing_FStar.Real.op_Less_Equals_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Plus_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(36,6-36,8); use=FStar.Real.fsti(36,6-36,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 FStar.Real.real))
     (HasType (FStar.Real.op_Plus_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Plus_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Plus_Dot))
  :named typing_FStar.Real.op_Plus_Dot))
; free var typing
;;; Fact-ids: Name FStar.Real.real; Namespace FStar.Real
(assert
 (! (HasType FStar.Real.real (Tm_type U_zero)) :named typing_FStar.Real.real))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__hd @u0 @x1 @x2) @x1))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__hd))
  :named typing_Prims.__proj__Cons__item__hd))
; free var typing
;;; Fact-ids: Name Prims.__proj__Cons__item__tl; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,20-578,22); use=Prims.fst(578,20-578,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (Prims.__proj__Cons__item__tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((Prims.__proj__Cons__item__tl @u0 @x1 @x2))
    :qid typing_Prims.__proj__Cons__item__tl))
  :named typing_Prims.__proj__Cons__item__tl))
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
;;; Fact-ids: Name Prims.l_Exists; Namespace Prims
(assert
 (! ;; def=Prims.fst(477,11-477,19); use=Prims.fst(477,11-477,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0)))
     (HasType (Prims.l_Exists @u0 @x1 @x2) Prims.prop))
    :pattern ((Prims.l_Exists @u0 @x1 @x2))
    :qid typing_Prims.l_Exists))
  :named typing_Prims.l_Exists))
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
;;; Fact-ids: Name PulseCore.FractionalPermission.perm; Namespace PulseCore.FractionalPermission
(assert
 (! (HasType PulseCore.FractionalPermission.perm (Tm_type U_zero))
  :named typing_PulseCore.FractionalPermission.perm))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,4-110,11); use=PulseCore.Preorder.fst(110,4-110,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (PulseCore.Preorder.extends @u0 @x1 @x2)
      (FStar.Preorder.preorder @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.extends))
  :named typing_PulseCore.Preorder.extends))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (PulseCore.Preorder.hist @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Preorder.extends_))
  :named typing_PulseCore.Preorder.extends_))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,4-94,8); use=PulseCore.Preorder.fst(94,4-94,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (PulseCore.Preorder.hist @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((PulseCore.Preorder.hist @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.hist))
  :named typing_PulseCore.Preorder.hist))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(296,4-296,22); use=PulseCore.Preorder.fst(296,4-296,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (PulseCore.Preorder.history_composable @u0 @x1 @x2)
      (FStar.PCM.symrel @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.history_composable @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.history_composable))
  :named typing_PulseCore.Preorder.history_composable))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.history_compose; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(309,4-309,19); use=PulseCore.Preorder.fst(309,4-309,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.history @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_237f8d9ec9a9753dc0b6ef2de395c36b @u0 @x1 @x2 @x3)))
     (HasType
      (PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4)
      (PulseCore.Preorder.history @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.history_compose @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Preorder.history_compose))
  :named typing_PulseCore.Preorder.history_compose))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(35,4-35,20); use=PulseCore.Preorder.fst(35,4-35,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (PulseCore.Preorder.induces_preorder @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.Preorder.induces_preorder @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.induces_preorder))
  :named typing_PulseCore.Preorder.induces_preorder))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,4-126,16); use=PulseCore.Preorder.fst(126,4-126,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (PulseCore.Preorder.p_composable @u0 @x1 @x2)
      (FStar.PCM.symrel @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.p_composable))
  :named typing_PulseCore.Preorder.p_composable))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,4-130,8); use=PulseCore.Preorder.fst(130,4-130,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 @u0 @x1 @x2 @x3)))
     (HasType (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4) (PulseCore.Preorder.hist @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Preorder.p_op))
  :named typing_PulseCore.Preorder.p_op))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(370,4-370,15); use=PulseCore.Preorder.fst(370,4-370,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (PulseCore.Preorder.pcm_history @u0 @x1 @x2)
      (FStar.PCM.pcm @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.pcm_history @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.pcm_history))
  :named typing_PulseCore.Preorder.pcm_history))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(383,4-383,24); use=PulseCore.Preorder.fst(383,4-383,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2)
      (FStar.Preorder.preorder @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.pcm_history_preorder))
  :named typing_PulseCore.Preorder.pcm_history_preorder))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.qhistory; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.qhistory))
  :named typing_PulseCore.Preorder.qhistory))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.unit_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(320,4-320,16); use=PulseCore.Preorder.fst(320,4-320,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (PulseCore.Preorder.unit_history @u0 @x1 @x2) (PulseCore.Preorder.history @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.unit_history @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.unit_history))
  :named typing_PulseCore.Preorder.unit_history))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.uu___is_Current; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.history @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.uu___is_Current @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((PulseCore.Preorder.uu___is_Current @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.uu___is_Current))
  :named typing_PulseCore.Preorder.uu___is_Current))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.uu___is_Witnessed; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(282,4-282,13); use=PulseCore.Preorder.fst(282,4-282,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.history @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.uu___is_Witnessed @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((PulseCore.Preorder.uu___is_Witnessed @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.uu___is_Witnessed))
  :named typing_PulseCore.Preorder.uu___is_Witnessed))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.vhist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(217,4-217,9); use=PulseCore.Preorder.fst(217,4-217,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (PulseCore.Preorder.vhist @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((PulseCore.Preorder.vhist @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.vhist))
  :named typing_PulseCore.Preorder.vhist))
; typing_Tm_abs_2731b09397256d9a47374d9f82e2d034
;;; Fact-ids: Name FStar.Preorder.reflexive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(25,2-25,23); use=FStar.Preorder.fst(25,2-25,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2731b09397256d9a47374d9f82e2d034 @x0 @u1 @x2))
    :qid typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
  :named typing_Tm_abs_2731b09397256d9a47374d9f82e2d034))
; typing_Tm_abs_2bb584767ab55cd1adac99661e3bf03e
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(380,21-380,25); use=PulseCore.Preorder.fst(380,21-380,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_2bb584767ab55cd1adac99661e3bf03e @u0 @x1 @x2)
     (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u0 @x1 @x2))
    :pattern ((Tm_abs_2bb584767ab55cd1adac99661e3bf03e @u0 @x1 @x2))
    :qid typing_Tm_abs_2bb584767ab55cd1adac99661e3bf03e))
  :named typing_Tm_abs_2bb584767ab55cd1adac99661e3bf03e))
; typing_Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,48-37,49); use=PulseCore.Preorder.fst(36,48-37,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_30e5b05cda0fbfd4708e6e5739881621 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba))
  :named typing_Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba))
; typing_Tm_abs_5fa10f0f276cff829eebea92291b7a59
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(127,15-127,41); use=PulseCore.Preorder.fst(127,15-127,41)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u0 @x1 @x2)
     (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2))
    :pattern ((Tm_abs_5fa10f0f276cff829eebea92291b7a59 @u0 @x1 @x2))
    :qid typing_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
  :named typing_Tm_abs_5fa10f0f276cff829eebea92291b7a59))
; typing_Tm_abs_a554333e41fe09d0a618a331aa416c78
;;; Fact-ids: Name FStar.PCM.compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(92,2-94,3); use=FStar.PCM.fst(92,2-94,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a554333e41fe09d0a618a331aa416c78 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
  :named typing_Tm_abs_a554333e41fe09d0a618a331aa416c78))
; typing_Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,48-37,49); use=PulseCore.Preorder.fst(36,48-37,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1))
  :named typing_Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1))
; typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,15-28,60); use=FStar.Preorder.fst(28,15-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_cafb707b7f037edb87efddab40dde2b8 @x0 @u1 @x2))
    :qid typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
  :named typing_Tm_abs_cafb707b7f037edb87efddab40dde2b8))
; typing_Tm_abs_d414ac47f898e6d572d39799778bcd7f
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(299,4-307,22); use=PulseCore.Preorder.fst(299,4-307,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_d414ac47f898e6d572d39799778bcd7f @u0 @x1 @x2)
     (Tm_arrow_a888148f8d611d39df3725b7d2673ca6 @u0 @x1 @x2))
    :pattern ((Tm_abs_d414ac47f898e6d572d39799778bcd7f @u0 @x1 @x2))
    :qid typing_Tm_abs_d414ac47f898e6d572d39799778bcd7f))
  :named typing_Tm_abs_d414ac47f898e6d572d39799778bcd7f))
; typing_Tm_abs_da3949bbae6a9c95316e14df5c83b6bf
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(385,4-390,23); use=PulseCore.Preorder.fst(385,4-390,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_da3949bbae6a9c95316e14df5c83b6bf @u0 @x1 @x2)
     (Tm_arrow_a888148f8d611d39df3725b7d2673ca6 @u0 @x1 @x2))
    :pattern ((Tm_abs_da3949bbae6a9c95316e14df5c83b6bf @u0 @x1 @x2))
    :qid typing_Tm_abs_da3949bbae6a9c95316e14df5c83b6bf))
  :named typing_Tm_abs_da3949bbae6a9c95316e14df5c83b6bf))
; typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_dee702e12f23a86ceb02d2057cb9c94e @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
  :named typing_Tm_abs_dee702e12f23a86ceb02d2057cb9c94e))
; typing_Tm_abs_e0f4762bfbd4803896d91b951f187426
;;; Fact-ids: Name FStar.Preorder.transitive; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(28,21-28,60); use=FStar.Preorder.fst(28,21-28,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e0f4762bfbd4803896d91b951f187426 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
  :named typing_Tm_abs_e0f4762bfbd4803896d91b951f187426))
; typing_Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,17-37,49); use=PulseCore.Preorder.fst(36,17-37,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21))
  :named typing_Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21))
; typing_Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(36,9-37,49); use=PulseCore.Preorder.fst(36,9-37,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63))
  :named typing_Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63))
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
(declare-fun uu___1801 () Universe)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_dc2f4732180657d000687a507972075b))
  :named @kick_partial_app_dc2f4732180657d000687a507972075b))

(declare-fun Tm_refine_01f12c945dcf472a68776c8cc864d174 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=PulseCore.Preorder.fst(403,38-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_01f12c945dcf472a68776c8cc864d174 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_01f12c945dcf472a68776c8cc864d174 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_01f12c945dcf472a68776c8cc864d174))
  :named refinement_kinding_Tm_refine_01f12c945dcf472a68776c8cc864d174))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=PulseCore.Preorder.fst(403,38-423,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_01f12c945dcf472a68776c8cc864d174 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(161,21-161,41); use=PulseCore.Preorder.fst(403,38-423,52)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=PulseCore.Preorder.fst(403,38-423,52)
       (FStar.PCM.composable
        @u2
        (PulseCore.Preorder.history @u2 @x3 @x4)
        (PulseCore.Preorder.pcm_history @u2 @x3 @x4)
        @x5
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_01f12c945dcf472a68776c8cc864d174 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_01f12c945dcf472a68776c8cc864d174))
  :named refinement_interpretation_Tm_refine_01f12c945dcf472a68776c8cc864d174))
; haseq for Tm_refine_01f12c945dcf472a68776c8cc864d174
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=PulseCore.Preorder.fst(403,38-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_01f12c945dcf472a68776c8cc864d174 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_01f12c945dcf472a68776c8cc864d174 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_01f12c945dcf472a68776c8cc864d174))
  :named haseqTm_refine_01f12c945dcf472a68776c8cc864d174))




(declare-fun Tm_refine_76fa94111feda889702614f4bf3fa308 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_76fa94111feda889702614f4bf3fa308 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_76fa94111feda889702614f4bf3fa308 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_76fa94111feda889702614f4bf3fa308))
  :named refinement_kinding_Tm_refine_76fa94111feda889702614f4bf3fa308))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_76fa94111feda889702614f4bf3fa308 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(159,4-159,18); use=PulseCore.Preorder.fst(403,7-423,52)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=PulseCore.Preorder.fst(403,7-423,52)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (PulseCore.Preorder.history @u2 @x3 @x4))
         (PulseCore.Preorder.pcm_history @u2 @x3 @x4))
        @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=PulseCore.Preorder.fst(403,7-423,52)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=PulseCore.Preorder.fst(403,7-423,52)
       (FStar.PCM.compatible
        @u2
        (PulseCore.Preorder.history @u2 @x3 @x4)
        (PulseCore.Preorder.pcm_history @u2 @x3 @x4)
        @x5
        @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=PulseCore.Preorder.fst(403,7-423,52)
      (forall ((@x8 Term))
       (! (implies
         (HasType @x8 (Tm_refine_01f12c945dcf472a68776c8cc864d174 @u2 @x3 @x4 @x6))
         ;; def=FStar.PCM.fst(162,7-163,52); use=PulseCore.Preorder.fst(403,7-423,52)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=PulseCore.Preorder.fst(403,7-423,52)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=PulseCore.Preorder.fst(403,7-423,52)
           (FStar.PCM.composable
            @u2
            (PulseCore.Preorder.history @u2 @x3 @x4)
            (PulseCore.Preorder.pcm_history @u2 @x3 @x4)
            @x5
            @x8))
          ;; def=FStar.PCM.fst(163,7-163,52); use=PulseCore.Preorder.fst(403,7-423,52)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=PulseCore.Preorder.fst(403,7-423,52)
           (=
            (FStar.PCM.op
             @u2
             (PulseCore.Preorder.history @u2 @x3 @x4)
             (PulseCore.Preorder.pcm_history @u2 @x3 @x4)
             @x6
             @x8)
            @x7)
           ;; def=FStar.PCM.fst(163,30-163,51); use=PulseCore.Preorder.fst(403,7-423,52)
           (=
            (FStar.PCM.op
             @u2
             (PulseCore.Preorder.history @u2 @x3 @x4)
             (PulseCore.Preorder.pcm_history @u2 @x3 @x4)
             @x5
             @x8)
            @x1))))
        :pattern
         ((FStar.PCM.composable
           @u2
           (PulseCore.Preorder.history @u2 @x3 @x4)
           (PulseCore.Preorder.pcm_history @u2 @x3 @x4)
           @x6
           @x8))
        :qid refinement_interpretation_Tm_refine_76fa94111feda889702614f4bf3fa308.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_76fa94111feda889702614f4bf3fa308 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_76fa94111feda889702614f4bf3fa308))
  :named refinement_interpretation_Tm_refine_76fa94111feda889702614f4bf3fa308))
; haseq for Tm_refine_76fa94111feda889702614f4bf3fa308
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_76fa94111feda889702614f4bf3fa308 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_76fa94111feda889702614f4bf3fa308 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_76fa94111feda889702614f4bf3fa308))
  :named haseqTm_refine_76fa94111feda889702614f4bf3fa308))

(declare-fun Tm_refine_5903a7f483582296f9ebfff99b76ca5b (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_5903a7f483582296f9ebfff99b76ca5b @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_5903a7f483582296f9ebfff99b76ca5b @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5903a7f483582296f9ebfff99b76ca5b))
  :named refinement_kinding_Tm_refine_5903a7f483582296f9ebfff99b76ca5b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5903a7f483582296f9ebfff99b76ca5b @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u2 @x3 @x4))
      ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.Preorder.fst(403,7-423,52)
      (exists ((@x5 Term))
       (! (and
         (HasType @x5 (PulseCore.Preorder.history @u2 @x3 @x4))
         ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=PulseCore.Preorder.fst(403,7-423,52)
         (Valid
          ;; def=FStar.IndefiniteDescription.fsti(29,71-29,74); use=PulseCore.Preorder.fst(403,7-423,52)
          (ApplyTT @x1 @x5)))
        :qid refinement_interpretation_Tm_refine_5903a7f483582296f9ebfff99b76ca5b.1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5903a7f483582296f9ebfff99b76ca5b @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_5903a7f483582296f9ebfff99b76ca5b))
  :named refinement_interpretation_Tm_refine_5903a7f483582296f9ebfff99b76ca5b))
; haseq for Tm_refine_5903a7f483582296f9ebfff99b76ca5b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(29,43-29,77); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5903a7f483582296f9ebfff99b76ca5b @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_5903a7f483582296f9ebfff99b76ca5b @u0 @x1 @x2))))
    :qid haseqTm_refine_5903a7f483582296f9ebfff99b76ca5b))
  :named haseqTm_refine_5903a7f483582296f9ebfff99b76ca5b))
(declare-fun Tm_refine_0da5c519ebf2847467daafc648582d9c (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_0da5c519ebf2847467daafc648582d9c @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_0da5c519ebf2847467daafc648582d9c @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0da5c519ebf2847467daafc648582d9c))
  :named refinement_kinding_Tm_refine_0da5c519ebf2847467daafc648582d9c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0da5c519ebf2847467daafc648582d9c @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(403,7-423,52)
      (Valid
       ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(403,7-423,52)
       (FStar.PCM.composable @u2 (PulseCore.Preorder.history @u2 @x3 @x4) @x5 @x6 @x1))
      ;; def=PulseCore.Preorder.fst(417,66-417,85); use=PulseCore.Preorder.fst(403,7-423,52)
      (= (FStar.PCM.op @u2 (PulseCore.Preorder.history @u2 @x3 @x4) @x5 @x1 @x6) @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0da5c519ebf2847467daafc648582d9c @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_0da5c519ebf2847467daafc648582d9c))
  :named refinement_interpretation_Tm_refine_0da5c519ebf2847467daafc648582d9c))
; haseq for Tm_refine_0da5c519ebf2847467daafc648582d9c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.Preorder.fst(403,7-423,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0da5c519ebf2847467daafc648582d9c @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0da5c519ebf2847467daafc648582d9c @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_0da5c519ebf2847467daafc648582d9c))
  :named haseqTm_refine_0da5c519ebf2847467daafc648582d9c))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_3810ecd3c504c85e33b16a593f49c78a))
  :named @kick_partial_app_3810ecd3c504c85e33b16a593f49c78a))


(declare-fun Tm_abs_759f1bd4e9b9c5a847539f103183fd2d (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(417,40-417,85); use=PulseCore.Preorder.fst(417,40-417,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u0 @x1 @x2))
    :pattern ((Tm_abs_759f1bd4e9b9c5a847539f103183fd2d @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_759f1bd4e9b9c5a847539f103183fd2d))
  :named typing_Tm_abs_759f1bd4e9b9c5a847539f103183fd2d))
; interpretation_Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(417,40-417,85); use=PulseCore.Preorder.fst(417,40-417,85)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_and
      (FStar.PCM.composable @u1 (PulseCore.Preorder.history @u1 @x2 @x3) @x4 @x5 @x0)
      (Prims.eq2
       @u1
       (PulseCore.Preorder.history @u1 @x2 @x3)
       (FStar.PCM.op @u1 (PulseCore.Preorder.history @u1 @x2 @x3) @x4 @x0 @x5)
       @x6)))
    :pattern ((ApplyTT (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_759f1bd4e9b9c5a847539f103183fd2d))
  :named interpretation_Tm_abs_759f1bd4e9b9c5a847539f103183fd2d))




















; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.pcm_history_preorder@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.pcm_history_preorder @u0 @x1 @x2))
    :qid @kick_partial_app_74004fe41de91f1a756fcdba06f8a31f))
  :named @kick_partial_app_74004fe41de91f1a756fcdba06f8a31f))

(declare-fun Tm_refine_69ef91ae3dc46424bf771ae40e780209 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(399,8-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_69ef91ae3dc46424bf771ae40e780209 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_69ef91ae3dc46424bf771ae40e780209 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_69ef91ae3dc46424bf771ae40e780209))
  :named refinement_kinding_Tm_refine_69ef91ae3dc46424bf771ae40e780209))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(399,8-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_69ef91ae3dc46424bf771ae40e780209 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=PulseCore.Preorder.fst(396,3-425,6)
      (not
       ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(396,3-425,6)
       (and
        ;; def=PulseCore.Preorder.fst(400,20-400,54); use=PulseCore.Preorder.fst(396,3-425,6)
        (Valid
         ;; def=PulseCore.Preorder.fst(400,20-400,54); use=PulseCore.Preorder.fst(396,3-425,6)
         (FStar.PCM.compatible
          @u2
          (PulseCore.Preorder.history @u2 @x3 @x4)
          (PulseCore.Preorder.pcm_history @u2 @x3 @x4)
          @x5
          @x6))
        ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(396,3-425,6)
        (forall ((@x8 Term))
         (! (implies
           (and
            (HasType @x8 Prims.unit)
            ;; def=PulseCore.Preorder.fst(401,19-401,55); use=PulseCore.Preorder.fst(396,3-425,6)
            (Valid
             ;; def=PulseCore.Preorder.fst(401,19-401,55); use=PulseCore.Preorder.fst(396,3-425,6)
             (ApplyTT
              (ApplyTT
               (ApplyTT (ApplyTT (PulseCore.Preorder.pcm_history_preorder@tok @u2) @x3) @x4)
               @x6)
              (ApplyTT @x7 @x6))))
           ;; def=Prims.fst(588,86-588,93); use=PulseCore.Preorder.fst(396,3-425,6)
           (not
            ;; def=Prims.fst(588,86-588,93); use=PulseCore.Preorder.fst(396,3-425,6)
            (= @x8 @x1)))
          :qid refinement_interpretation_Tm_refine_69ef91ae3dc46424bf771ae40e780209.1))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_69ef91ae3dc46424bf771ae40e780209 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_69ef91ae3dc46424bf771ae40e780209))
  :named refinement_interpretation_Tm_refine_69ef91ae3dc46424bf771ae40e780209))
; haseq for Tm_refine_69ef91ae3dc46424bf771ae40e780209
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(399,8-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_69ef91ae3dc46424bf771ae40e780209 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_69ef91ae3dc46424bf771ae40e780209 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_69ef91ae3dc46424bf771ae40e780209))
  :named haseqTm_refine_69ef91ae3dc46424bf771ae40e780209))
; x: history a p -> y: history a p -> f: frame_preserving_upd pcm_history x y -> v: history a p   -> Lemma (requires compatible pcm_history x v) (ensures pcm_history_preorder v (f v)) [SMTPat ()]
(declare-fun Tm_arrow_fb59b0c1861e206da407803efbf9eb7d (Universe Term Term) Term)
; kinding_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(396,17-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_fb59b0c1861e206da407803efbf9eb7d @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_fb59b0c1861e206da407803efbf9eb7d @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d))
  :named kinding_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(396,17-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fb59b0c1861e206da407803efbf9eb7d @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fb59b0c1861e206da407803efbf9eb7d @u2 @x3 @x4)))
    :qid PulseCore.Preorder_pre_typing_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d))
  :named PulseCore.Preorder_pre_typing_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d))
; interpretation_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(396,17-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb59b0c1861e206da407803efbf9eb7d @u1 @x2 @x3))
     (and
      ;; def=PulseCore.Preorder.fst(396,17-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(396,3-425,6)
          (Valid
           ;; def=PulseCore.Preorder.fst(400,20-400,54); use=PulseCore.Preorder.fst(396,3-425,6)
           (FStar.PCM.compatible
            @u1
            (PulseCore.Preorder.history @u1 @x2 @x3)
            (PulseCore.Preorder.pcm_history @u1 @x2 @x3)
            @x4
            @x7))
          (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.history @u1 @x2 @x3))
          (HasType
           @x6
           (FStar.PCM.frame_preserving_upd
            @u1
            (PulseCore.Preorder.history @u1 @x2 @x3)
            (PulseCore.Preorder.pcm_history @u1 @x2 @x3)
            @x4
            @x5))
          (HasType @x7 (PulseCore.Preorder.history @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7)
          (Tm_refine_69ef91ae3dc46424bf771ae40e780209 @u1 @x2 @x3 @x4 @x7 @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6) @x7))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(396,17-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d.2))
      ;; def=PulseCore.Preorder.fst(396,17-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.history @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d.3))
      ;; def=PulseCore.Preorder.fst(396,17-402,21); use=PulseCore.Preorder.fst(396,3-425,6)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 (PulseCore.Preorder.history @u1 @x2 @x3))
          (HasType @x5 (PulseCore.Preorder.history @u1 @x2 @x3))
          (HasType
           @x6
           (FStar.PCM.frame_preserving_upd
            @u1
            (PulseCore.Preorder.history @u1 @x2 @x3)
            (PulseCore.Preorder.pcm_history @u1 @x2 @x3)
            @x4
            @x5)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x4) @x5) @x6))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb59b0c1861e206da407803efbf9eb7d @u1 @x2 @x3)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d))
  :named PulseCore.Preorder_interpretation_Tm_arrow_fb59b0c1861e206da407803efbf9eb7d))

; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.Preorder.induces_preorder PulseCore.Preorder.pcm_history
;           PulseCore.Preorder.pcm_history_preorder ==>
;         p pure_result) ==>
;     (forall (x: PulseCore.Preorder.history a p)
;         (y: PulseCore.Preorder.history a p)
;         (f: FStar.PCM.frame_preserving_upd PulseCore.Preorder.pcm_history x y)
;         (v: PulseCore.Preorder.history a p)
;         (_: Prims.squash (FStar.PCM.compatible PulseCore.Preorder.pcm_history x v)).
;         (* - Could not prove post-condition *)
;         PulseCore.Preorder.pcm_history.refine v /\
;         FStar.PCM.compatible PulseCore.Preorder.pcm_history x v) /\
;     (forall (x: PulseCore.Preorder.history a p)
;         (y: PulseCore.Preorder.history a p)
;         (f: FStar.PCM.frame_preserving_upd PulseCore.Preorder.pcm_history x y)
;         (v: PulseCore.Preorder.history a p).
;         (forall (_: Prims.squash (FStar.PCM.compatible PulseCore.Preorder.pcm_history x v)).
;             (* - Could not prove post-condition *)
;             PulseCore.Preorder.pcm_history.refine v /\
;             FStar.PCM.compatible PulseCore.Preorder.pcm_history x v) /\
;         (forall (p: Prims.pure_post Prims.unit).
;             FStar.PCM.compatible PulseCore.Preorder.pcm_history x v /\
;             (forall (pure_result: Prims.unit).
;                 PulseCore.Preorder.pcm_history_preorder v (f v) ==> p pure_result) ==>
;             (forall (b: FStar.PCM.pcm (PulseCore.Preorder.history a p)).
;                 PulseCore.Preorder.pcm_history == b ==>
;                 (forall (v_new: PulseCore.Preorder.history a p).
;                     PulseCore.Preorder.pcm_history.refine v_new /\
;                     FStar.PCM.compatible PulseCore.Preorder.pcm_history y v_new ==>
;                     (forall (frame:
;                         PulseCore.Preorder.history a p
;                           {FStar.PCM.composable PulseCore.Preorder.pcm_history x frame}).
;                         FStar.PCM.composable PulseCore.Preorder.pcm_history y frame ==>
;                         FStar.PCM.op PulseCore.Preorder.pcm_history x frame == v ==>
;                         FStar.PCM.composable PulseCore.Preorder.pcm_history x frame ==>
;                         FStar.PCM.composable PulseCore.Preorder.pcm_history y frame)) /\
;                 PulseCore.Preorder.pcm_history.refine v /\
;                 FStar.PCM.compatible PulseCore.Preorder.pcm_history x v /\
;                 (forall (any_result: PulseCore.Preorder.history a p).
;                     v == any_result ==>
;                     (forall (any_result:
;                         v_new:
;                         PulseCore.Preorder.history a p
;                           { PulseCore.Preorder.pcm_history.refine v_new /\
;                             FStar.PCM.compatible PulseCore.Preorder.pcm_history y v_new /\
;                             (forall (frame:
;                                 PulseCore.Preorder.history a p
;                                   {FStar.PCM.composable PulseCore.Preorder.pcm_history x frame}).
;                                 {:pattern
;                                 FStar.PCM.composable PulseCore.Preorder.pcm_history x frame}
;                                 FStar.PCM.composable PulseCore.Preorder.pcm_history y frame /\
;                                 (FStar.PCM.op PulseCore.Preorder.pcm_history x frame == v ==>
;                                   FStar.PCM.op PulseCore.Preorder.pcm_history y frame == v_new)) }).
;                         f v == any_result ==>
;                         (forall (k: Prims.pure_post Prims.unit).
;                             (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;                             (~(Witnessed? (x, v, any_result)._1 && Witnessed? (x, v, any_result)._2 &&
;                                 Witnessed? (x, v, any_result)._3) /\
;                               ~(Current? (x, v, any_result)._1 && Witnessed? (x, v, any_result)._2 &&
;                                 Witnessed? (x, v, any_result)._3) /\
;                               ~(Witnessed? (x, v, any_result)._1 && Current? (x, v, any_result)._2 &&
;                                 Witnessed? (x, v, any_result)._3) /\
;                               ~(Witnessed? (x, v, any_result)._1 && Witnessed? (x, v, any_result)._2 &&
;                                 Current? (x, v, any_result)._3) /\
;                               ~(Current? (x, v, any_result)._1 && Witnessed? (x, v, any_result)._2 &&
;                                 Current? (x, v, any_result)._3) /\
;                               ~(Witnessed? (x, v, any_result)._1 && Current? (x, v, any_result)._2 &&
;                                 Current? (x, v, any_result)._3) /\
;                               ~(Current? (x, v, any_result)._1 && Current? (x, v, any_result)._2 &&
;                                 Witnessed? (x, v, any_result)._3) /\
;                               ~(Current? (x, v, any_result)._1 && Current? (x, v, any_result)._2 &&
;                                 Current? (x, v, any_result)._3) ==>
;                               Prims.l_False) /\
;                             (forall (b: PulseCore.Preorder.hist p)
;                                 (b: PulseCore.Preorder.hist p)
;                                 (b: PulseCore.Preorder.hist p).
;                                 (x,
;                                 v,
;                                 any_result) ==
;                                 (PulseCore.Preorder.Witnessed b,
;                                 PulseCore.Preorder.Witnessed b,
;                                 PulseCore.Preorder.Witnessed b) ==>
;                                 FStar.PCM.composable b x v /\
;                                 (forall (pure_result: Prims.unit).
;                                     FStar.PCM.composable b x v ==> k pure_result)) /\
;                             (~(Witnessed? (x, v, any_result)._1 && Witnessed? (x, v, any_result)._2 &&
;                                 Witnessed? (x, v, any_result)._3) ==>
;                               (forall (b: PulseCore.Preorder.vhist p)
;                                   (b: PulseCore.FractionalPermission.perm)
;                                   (b: PulseCore.Preorder.hist p)
;                                   (b: PulseCore.Preorder.hist p).
;                                   (x,
;                                   v,
;                                   any_result) ==
;                                   (PulseCore.Preorder.Current b b,
;                                   PulseCore.Preorder.Witnessed b,
;                                   PulseCore.Preorder.Witnessed b) ==>
;                                   (forall (any_result: Prims.unit). k any_result)) /\
;                               (~(Current? (x, v, any_result)._1 && Witnessed? (x, v, any_result)._2 &&
;                                   Witnessed? (x, v, any_result)._3) ==>
;                                 (forall (b: PulseCore.Preorder.hist p)
;                                     (b: PulseCore.Preorder.vhist p)
;                                     (b: PulseCore.FractionalPermission.perm)
;                                     (b: PulseCore.Preorder.hist p).
;                                     (x,
;                                     v,
;                                     any_result) ==
;                                     (PulseCore.Preorder.Witnessed b,
;                                     PulseCore.Preorder.Current b b,
;                                     PulseCore.Preorder.Witnessed b) ==>
;                                     (forall (any_result: Prims.unit). k any_result)) /\
;                                 (~(Witnessed? (x, v, any_result)._1 &&
;                                     Current? (x, v, any_result)._2 &&
;                                     Witnessed? (x, v, any_result)._3) ==>
;                                   (forall (b: PulseCore.Preorder.hist p)
;                                       (b: PulseCore.Preorder.hist p)
;                                       (b: PulseCore.Preorder.vhist p)
;                                       (b: PulseCore.FractionalPermission.perm).
;                                       (x,
;                                       v,
;                                       any_result) ==
;                                       (PulseCore.Preorder.Witnessed b,
;                                       PulseCore.Preorder.Witnessed b,
;                                       PulseCore.Preorder.Current b b) ==>
;                                       FStar.PCM.composable b x v /\
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.PCM.composable b x v ==> k pure_result)) /\
;                                   (~(Witnessed? (x, v, any_result)._1 &&
;                                       Witnessed? (x, v, any_result)._2 &&
;                                       Current? (x, v, any_result)._3) ==>
;                                     (forall (b: PulseCore.Preorder.vhist p)
;                                         (b: PulseCore.FractionalPermission.perm)
;                                         (b: PulseCore.Preorder.hist p)
;                                         (b: PulseCore.Preorder.vhist p)
;                                         (b: PulseCore.FractionalPermission.perm).
;                                         (x,
;                                         v,
;                                         any_result) ==
;                                         (PulseCore.Preorder.Current b b,
;                                         PulseCore.Preorder.Witnessed b,
;                                         PulseCore.Preorder.Current b b) ==>
;                                         (forall (any_result: Prims.unit). k any_result)) /\
;                                     (~(Current? (x, v, any_result)._1 &&
;                                         Witnessed? (x, v, any_result)._2 &&
;                                         Current? (x, v, any_result)._3) ==>
;                                       (forall (b: PulseCore.Preorder.hist p)
;                                           (b: PulseCore.Preorder.vhist p)
;                                           (b: PulseCore.FractionalPermission.perm)
;                                           (b: PulseCore.Preorder.vhist p)
;                                           (b: PulseCore.FractionalPermission.perm).
;                                           (x,
;                                           v,
;                                           any_result) ==
;                                           (PulseCore.Preorder.Witnessed b,
;                                           PulseCore.Preorder.Current b b,
;                                           PulseCore.Preorder.Current b b) ==>
;                                           (forall (any_result: Prims.unit). k any_result)) /\
;                                       (~(Witnessed? (x, v, any_result)._1 &&
;                                           Current? (x, v, any_result)._2 &&
;                                           Current? (x, v, any_result)._3) ==>
;                                         (forall (b: PulseCore.Preorder.vhist p)
;                                             (b: PulseCore.FractionalPermission.perm)
;                                             (b: PulseCore.Preorder.vhist p)
;                                             (b: PulseCore.FractionalPermission.perm)
;                                             (b: PulseCore.Preorder.hist p).
;                                             (x,
;                                             v,
;                                             any_result) ==
;                                             (PulseCore.Preorder.Current b b,
;                                             PulseCore.Preorder.Current b b,
;                                             PulseCore.Preorder.Witnessed b) ==>
;                                             (forall (x: PulseCore.Preorder.history a p).
;                                                 FStar.PCM.composable b x x ==>
;                                                 FStar.PCM.composable b x x) /\
;                                             (forall (frame: PulseCore.Preorder.history a p).
;                                                 (* - Could not prove post-condition *)
;                                                 FStar.PCM.composable b x frame ==>
;                                                 FStar.PCM.composable b frame x) /\
;                                             (exists (x: PulseCore.Preorder.history a p).
;                                                 FStar.PCM.composable b x x /\
;                                                 FStar.PCM.op b x x == v) /\
;                                             (forall (any_result:
;                                                 p:
;                                                 (_: PulseCore.Preorder.history a p -> Prims.prop)
;                                                   {exists (x: PulseCore.Preorder.history a p). p x})
;                                               .
;                                                 (fun frame ->
;                                                     FStar.PCM.composable b x frame /\
;                                                     FStar.PCM.op b frame x == v) ==
;                                                 any_result ==>
;                                                 (forall (any_result:
;                                                     x:
;                                                     PulseCore.Preorder.history a p
;                                                       { FStar.PCM.composable b x x /\
;                                                         FStar.PCM.op b x x == v }).
;                                                     FStar.IndefiniteDescription.indefinite_description_ghost
;                                                       (PulseCore.Preorder.history a p)
;                                                       (fun frame ->
;                                                           FStar.PCM.composable b x frame /\
;                                                           FStar.PCM.op b frame x == v) ==
;                                                     any_result ==>
;                                                     (forall (return_val:
;                                                         x:
;                                                         PulseCore.Preorder.history a p
;                                                           { FStar.PCM.composable b x x /\
;                                                             FStar.PCM.op b x x == v }).
;                                                         return_val ==
;                                                         FStar.IndefiniteDescription.indefinite_description_ghost
;                                                           (PulseCore.Preorder.history a p)
;                                                           (fun frame ->
;                                                               FStar.PCM.composable b x frame /\
;                                                               FStar.PCM.op b frame x == v) ==>
;                                                         FStar.IndefiniteDescription.indefinite_description_ghost
;                                                           (PulseCore.Preorder.history a p)
;                                                           (fun frame ->
;                                                               FStar.PCM.composable b x frame /\
;                                                               FStar.PCM.op b frame x == v) ==
;                                                         return_val ==>
;                                                         (forall (k: Prims.pure_post Prims.unit).
;                                                             (forall (x: Prims.unit).
;                                                                 {:pattern Prims.guard_free (k x)}
;                                                                 k x ==> k x) ==>
;                                                             (~(Current? return_val) /\
;                                                               ~(Witnessed? return_val) ==>
;                                                               Prims.l_False) /\
;                                                             (forall (b: PulseCore.Preorder.vhist p)
;                                                                 (b:
;                                                                 PulseCore.FractionalPermission.perm)
;                                                               .
;                                                                 return_val ==
;                                                                 PulseCore.Preorder.Current b b ==>
;                                                                 (forall (any_result: Prims.unit).
;                                                                     k any_result)) /\
;                                                             (~(Current? return_val) ==>
;                                                               (forall (b: PulseCore.Preorder.hist p)
;                                                                 .
;                                                                   return_val ==
;                                                                   PulseCore.Preorder.Witnessed b ==>
;                                                                   PulseCore.Preorder.extends b b /\
;                                                                   (forall (pure_result: Prims.unit).
;                                                                       PulseCore.Preorder.extends b b ==>
;                                                                       b == b /\
;                                                                       (forall (pure_result:
;                                                                           Prims.unit).
;                                                                           b == b ==>
;                                                                           FStar.PCM.composable b
;                                                                             x
;                                                                             (PulseCore.Preorder.Witnessed
;                                                                               b) /\
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               FStar.PCM.composable b
;                                                                                 x
;                                                                                 (PulseCore.Preorder.Witnessed
;                                                                                   b) ==>
;                                                                               k pure_result)))))))))
;                                         ) /\
;                                         (~(Current? (x, v, any_result)._1 &&
;                                             Current? (x, v, any_result)._2 &&
;                                             Witnessed? (x, v, any_result)._3) ==>
;                                           (forall (b: PulseCore.Preorder.vhist p)
;                                               (b: PulseCore.FractionalPermission.perm)
;                                               (b: PulseCore.Preorder.vhist p)
;                                               (b: PulseCore.FractionalPermission.perm)
;                                               (b: PulseCore.Preorder.vhist p)
;                                               (b: PulseCore.FractionalPermission.perm).
;                                               (x,
;                                               v,
;                                               any_result) ==
;                                               (PulseCore.Preorder.Current b b,
;                                               PulseCore.Preorder.Current b b,
;                                               PulseCore.Preorder.Current b b) ==>
;                                               (forall (x: PulseCore.Preorder.history a p).
;                                                   FStar.PCM.composable b x x ==>
;                                                   FStar.PCM.composable b x x) /\
;                                               (forall (frame: PulseCore.Preorder.history a p).
;                                                   (* - Could not prove post-condition *)
;                                                   FStar.PCM.composable b x frame ==>
;                                                   FStar.PCM.composable b frame x) /\
;                                               (exists (x: PulseCore.Preorder.history a p).
;                                                   FStar.PCM.composable b x x /\
;                                                   FStar.PCM.op b x x == v) /\
;                                               (forall (any_result:
;                                                   p:
;                                                   (_: PulseCore.Preorder.history a p -> Prims.prop)
;                                                     { exists (x: PulseCore.Preorder.history a p).
;                                                         p x }).
;                                                   (fun frame ->
;                                                       FStar.PCM.composable b x frame /\
;                                                       FStar.PCM.op b frame x == v) ==
;                                                   any_result ==>
;                                                   (forall (any_result:
;                                                       x:
;                                                       PulseCore.Preorder.history a p
;                                                         { FStar.PCM.composable b x x /\
;                                                           FStar.PCM.op b x x == v }).
;                                                       FStar.IndefiniteDescription.indefinite_description_ghost
;                                                         (PulseCore.Preorder.history a p)
;                                                         (fun frame ->
;                                                             FStar.PCM.composable b x frame /\
;                                                             FStar.PCM.op b frame x == v) ==
;                                                       any_result ==>
;                                                       (forall (return_val:
;                                                           x:
;                                                           PulseCore.Preorder.history a p
;                                                             { FStar.PCM.composable b x x /\
;                                                               FStar.PCM.op b x x == v }).
;                                                           return_val ==
;                                                           FStar.IndefiniteDescription.indefinite_description_ghost
;                                                             (PulseCore.Preorder.history a p)
;                                                             (fun frame ->
;                                                                 FStar.PCM.composable b x frame /\
;                                                                 FStar.PCM.op b frame x == v) ==>
;                                                           FStar.IndefiniteDescription.indefinite_description_ghost
;                                                             (PulseCore.Preorder.history a p)
;                                                             (fun frame ->
;                                                                 FStar.PCM.composable b x frame /\
;                                                                 FStar.PCM.op b frame x == v) ==
;                                                           return_val ==>
;                                                           (forall (k: Prims.pure_post Prims.unit).
;                                                               (forall (x: Prims.unit).
;                                                                   {:pattern Prims.guard_free (k x)}
;                                                                   k x ==> k x) ==>
;                                                               (~(Current? return_val) /\
;                                                                 ~(Witnessed? return_val) ==>
;                                                                 Prims.l_False) /\
;                                                               (forall (b:
;                                                                   PulseCore.Preorder.vhist p)
;                                                                   (b:
;                                                                   PulseCore.FractionalPermission.perm)
;                                                                 .
;                                                                   return_val ==
;                                                                   PulseCore.Preorder.Current b b ==>
;                                                                   (forall (any_result: Prims.unit).
;                                                                       k any_result)) /\
;                                                               (~(Current? return_val) ==>
;                                                                 (forall (b:
;                                                                     PulseCore.Preorder.hist p).
;                                                                     return_val ==
;                                                                     PulseCore.Preorder.Witnessed b ==>
;                                                                     PulseCore.Preorder.extends b b /\
;                                                                     (forall (pure_result:
;                                                                         Prims.unit).
;                                                                         PulseCore.Preorder.extends b
;                                                                           b ==>
;                                                                         b == b /\
;                                                                         (forall (pure_result:
;                                                                             Prims.unit).
;                                                                             b == b ==>
;                                                                             FStar.PCM.composable b
;                                                                               x
;                                                                               (PulseCore.Preorder.Witnessed
;                                                                                 b) /\
;                                                                             (forall (pure_result:
;                                                                                 Prims.unit).
;                                                                                 FStar.PCM.composable
;                                                                                   b
;                                                                                   x
;                                                                                   (PulseCore.Preorder.Witnessed
;                                                                                     b) ==>
;                                                                                 k pure_result)))))))
;                                                   )))))))))))))))) /\
;     (forall (any_result:
;         (
;               x: PulseCore.Preorder.history a p ->
;               y: PulseCore.Preorder.history a p ->
;               f: FStar.PCM.frame_preserving_upd PulseCore.Preorder.pcm_history x y ->
;               v: PulseCore.Preorder.history a p
;             -> FStar.Pervasives.Lemma
;                 (requires FStar.PCM.compatible PulseCore.Preorder.pcm_history x v)
;                 (ensures PulseCore.Preorder.pcm_history_preorder v (f v))
;                 [SMTPat ()])).
;         (forall (x: PulseCore.Preorder.history a p)
;             (y: PulseCore.Preorder.history a p)
;             (f: FStar.PCM.frame_preserving_upd PulseCore.Preorder.pcm_history x y)
;             (v: PulseCore.Preorder.history a p).
;             {:pattern ()}
;             FStar.PCM.compatible PulseCore.Preorder.pcm_history x v ==>
;             PulseCore.Preorder.pcm_history_preorder v (f v)) ==>
;         (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm_history_induces_preorder’
(push) ;; push{0
; <fuel='0' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel ZFuel) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type uu___1801)) (HasType @x1 (FStar.Preorder.preorder uu___1801 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(396,3-425,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=PulseCore.Preorder.fst(394,10-395,59); use=PulseCore.Preorder.fst(396,3-425,6)
              (or
               label_2
               ;; def=PulseCore.Preorder.fst(394,10-395,59); use=PulseCore.Preorder.fst(396,3-425,6)
               (Valid
                ;; def=PulseCore.Preorder.fst(394,10-395,59); use=PulseCore.Preorder.fst(396,3-425,6)
                (PulseCore.Preorder.induces_preorder
                 uu___1801
                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                 (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                 (PulseCore.Preorder.pcm_history_preorder uu___1801 @x0 @x1)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(396,3-425,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(396,3-425,6)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(396,3-425,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(396,3-425,6)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(396,3-425,6)
         (and
          ;; def=PulseCore.Preorder.fst(396,3-425,6); use=PulseCore.Preorder.fst(396,3-425,6)
          (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
           (! (implies
             (and
              (HasType @x3 (PulseCore.Preorder.history uu___1801 @x0 @x1))
              (HasType @x4 (PulseCore.Preorder.history uu___1801 @x0 @x1))
              (HasType
               @x5
               (FStar.PCM.frame_preserving_upd
                uu___1801
                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                @x3
                @x4))
              (HasType @x6 (PulseCore.Preorder.history uu___1801 @x0 @x1))
              (HasType
               @x7
               (Prims.squash
                (FStar.PCM.compatible
                 uu___1801
                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                 (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                 @x3
                 @x6))))
             ;; def=FStar.PCM.fst(155,4-156,20); use=PulseCore.Preorder.fst(401,53-401,54)
             (and
              ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(401,53-401,54)
              (or
               label_3
               ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(401,53-401,54)
               (Valid
                ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(401,53-401,54)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___1801)
                   (PulseCore.Preorder.history uu___1801 @x0 @x1))
                  (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1))
                 @x6)))
              ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(401,53-401,54)
              (or
               label_4
               ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(401,53-401,54)
               (Valid
                ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(401,53-401,54)
                (FStar.PCM.compatible
                 uu___1801
                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                 (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                 @x3
                 @x6)))))
            :qid @query.3))
          ;; def=PulseCore.Preorder.fst(396,3-425,6); use=PulseCore.Preorder.fst(396,3-425,6)
          (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
           (! (implies
             (and
              (HasType @x3 (PulseCore.Preorder.history uu___1801 @x0 @x1))
              (HasType @x4 (PulseCore.Preorder.history uu___1801 @x0 @x1))
              (HasType
               @x5
               (FStar.PCM.frame_preserving_upd
                uu___1801
                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                @x3
                @x4))
              (HasType @x6 (PulseCore.Preorder.history uu___1801 @x0 @x1)))
             ;; def=Prims.fst(373,4-373,44); use=PulseCore.Preorder.fst(396,3-425,6)
             (and
              ;; def=PulseCore.Preorder.fst(403,7-423,52); use=PulseCore.Preorder.fst(403,7-423,52)
              (forall ((@x7 Term))
               (! (implies
                 (HasType
                  @x7
                  (Prims.squash
                   (FStar.PCM.compatible
                    uu___1801
                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                    (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                    @x3
                    @x6)))
                 ;; def=FStar.PCM.fst(155,4-156,20); use=PulseCore.Preorder.fst(403,7-423,52)
                 (and
                  ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(401,53-401,54)
                  (or
                   label_5
                   ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(403,7-423,52)
                   (Valid
                    ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(403,7-423,52)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___1801)
                       (PulseCore.Preorder.history uu___1801 @x0 @x1))
                      (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1))
                     @x6)))
                  ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(401,53-401,54)
                  (or
                   label_6
                   ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(403,7-423,52)
                   (Valid
                    ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(403,7-423,52)
                    (FStar.PCM.compatible
                     uu___1801
                     (PulseCore.Preorder.history uu___1801 @x0 @x1)
                     (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                     @x3
                     @x6)))))
                :qid @query.5))
              ;; def=Prims.fst(373,4-373,44); use=PulseCore.Preorder.fst(396,3-425,6)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                  ;; def=PulseCore.Preorder.fst(400,20-400,54); use=PulseCore.Preorder.fst(403,7-423,52)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(400,20-400,54); use=PulseCore.Preorder.fst(403,7-423,52)
                   (FStar.PCM.compatible
                    uu___1801
                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                    (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                    @x3
                    @x6))
                  ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(403,7-423,52)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (or label_7 (HasType @x8 Prims.unit))
                      ;; def=PulseCore.Preorder.fst(401,19-401,55); use=PulseCore.Preorder.fst(403,7-423,52)
                      (or
                       label_8
                       ;; def=PulseCore.Preorder.fst(401,19-401,55); use=PulseCore.Preorder.fst(403,7-423,52)
                       (Valid
                        ;; def=PulseCore.Preorder.fst(401,19-401,55); use=PulseCore.Preorder.fst(403,7-423,52)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (PulseCore.Preorder.pcm_history_preorder@tok uu___1801) @x0)
                           @x1)
                          @x6)
                         (ApplyTT @x5 @x6)))))
                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(403,7-423,52)
                     (Valid
                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(403,7-423,52)
                      (ApplyTT @x7 @x8)))
                    :pattern
                     (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(403,7-423,52)
                      (Valid
                       ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(403,7-423,52)
                       (ApplyTT @x7 @x8)))
                    :qid @query.7)))
                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                 (forall ((@x8 Term))
                  (! (implies
                    (and
                     (HasType
                      @x8
                      (FStar.PCM.pcm uu___1801 (PulseCore.Preorder.history uu___1801 @x0 @x1)))
                     ;; def=PulseCore.Preorder.fst(403,12-403,35); use=PulseCore.Preorder.fst(403,12-403,35)
                     (= (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1) @x8))
                    ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(403,7-423,52)
                    (and
                     ;; def=PulseCore.Preorder.fst(403,38-423,52); use=PulseCore.Preorder.fst(403,38-423,52)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 (PulseCore.Preorder.history uu___1801 @x0 @x1))
                         ;; def=FStar.PCM.fst(159,4-159,18); use=PulseCore.Preorder.fst(403,38-423,52)
                         (Valid
                          ;; def=FStar.PCM.fst(159,4-159,18); use=PulseCore.Preorder.fst(403,38-423,52)
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___1801)
                             (PulseCore.Preorder.history uu___1801 @x0 @x1))
                            (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1))
                           @x9))
                         ;; def=FStar.PCM.fst(160,4-160,24); use=PulseCore.Preorder.fst(403,38-423,52)
                         (Valid
                          ;; def=FStar.PCM.fst(160,4-160,24); use=PulseCore.Preorder.fst(403,38-423,52)
                          (FStar.PCM.compatible
                           uu___1801
                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                           (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                           @x4
                           @x9)))
                        ;; def=FStar.PCM.fst(159,4-163,53); use=PulseCore.Preorder.fst(403,38-423,52)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType
                             @x10
                             (Tm_refine_01f12c945dcf472a68776c8cc864d174 uu___1801 @x0 @x1 @x3))
                            ;; def=FStar.PCM.fst(162,7-162,27); use=PulseCore.Preorder.fst(403,38-423,52)
                            (Valid
                             ;; def=FStar.PCM.fst(162,7-162,27); use=PulseCore.Preorder.fst(403,38-423,52)
                             (FStar.PCM.composable
                              uu___1801
                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                              (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                              @x4
                              @x10))
                            ;; def=FStar.PCM.fst(163,8-163,25); use=PulseCore.Preorder.fst(403,38-423,52)
                            (=
                             (FStar.PCM.op
                              uu___1801
                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                              (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                              @x3
                              @x10)
                             @x6)
                            ;; def=FStar.PCM.fst(161,21-161,41); use=PulseCore.Preorder.fst(403,38-423,52)
                            (Valid
                             ;; def=FStar.PCM.fst(161,21-161,41); use=PulseCore.Preorder.fst(403,38-423,52)
                             (FStar.PCM.composable
                              uu___1801
                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                              (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                              @x3
                              @x10)))
                           ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(163,37-163,42)
                           (or
                            label_9
                            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(403,38-423,52)
                            (Valid
                             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(403,38-423,52)
                             (FStar.PCM.composable
                              uu___1801
                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                              (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                              @x4
                              @x10))))
                          :qid @query.10)))
                       :qid @query.9))
                     ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(404,19-404,20)
                     (or
                      label_10
                      ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(404,19-404,20)
                      (Valid
                       ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(404,19-404,20)
                       (ApplyTT
                        (ApplyTT
                         (ApplyTT
                          (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___1801)
                          (PulseCore.Preorder.history uu___1801 @x0 @x1))
                         (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1))
                        @x6)))
                     ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(404,19-404,20)
                     (or
                      label_11
                      ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(404,19-404,20)
                      (Valid
                       ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(404,19-404,20)
                       (FStar.PCM.compatible
                        uu___1801
                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                        (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                        @x3
                        @x6)))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                     (forall ((@x9 Term))
                      (! (implies
                        (and
                         (HasType @x9 (PulseCore.Preorder.history uu___1801 @x0 @x1))
                         ;; def=FStar.PCM.fst(154,2-154,3); use=PulseCore.Preorder.fst(403,7-423,52)
                         (= @x6 @x9))
                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType
                             @x10
                             (Tm_refine_76fa94111feda889702614f4bf3fa308
                              uu___1801
                              @x0
                              @x1
                              @x4
                              @x3
                              @x6))
                            ;; def=PulseCore.Preorder.fst(404,12-404,20); use=PulseCore.Preorder.fst(404,12-404,20)
                            (= (ApplyTT @x5 @x6) @x10))
                           ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(403,7-423,52)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 (Prims.pure_post U_zero Prims.unit))
                               ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(403,7-423,52)
                               (forall ((@x12 Term))
                                (! (implies
                                  ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(403,7-423,52)
                                  (Valid
                                   ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(403,7-423,52)
                                   (ApplyTT @x7 @x12))
                                  ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                   (ApplyTT @x11 @x12)))
                                 :weight 0
                                 :pattern ((ApplyTT @x11 @x12))
                                 :qid @query.14)))
                              ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(403,7-423,52)
                              (and
                               (implies
                                ;; def=PulseCore.Preorder.fst(406,10-415,49); use=PulseCore.Preorder.fst(406,10-415,49)
                                (and
                                 ;; def=PulseCore.Preorder.fst(406,10-406,47); use=PulseCore.Preorder.fst(406,10-406,47)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(406,10-406,47); use=PulseCore.Preorder.fst(406,10-406,47)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Witnessed
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10))))))
                                 ;; def=PulseCore.Preorder.fst(408,10-408,47); use=PulseCore.Preorder.fst(408,10-408,47)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(408,10-408,47); use=PulseCore.Preorder.fst(408,10-408,47)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Witnessed
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10))))))
                                 ;; def=PulseCore.Preorder.fst(409,10-409,47); use=PulseCore.Preorder.fst(409,10-409,47)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(409,10-409,47); use=PulseCore.Preorder.fst(409,10-409,47)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Witnessed
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10))))))
                                 ;; def=PulseCore.Preorder.fst(410,10-410,47); use=PulseCore.Preorder.fst(410,10-410,47)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(410,10-410,47); use=PulseCore.Preorder.fst(410,10-410,47)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Current
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10))))))
                                 ;; def=PulseCore.Preorder.fst(412,10-412,47); use=PulseCore.Preorder.fst(412,10-412,47)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(412,10-412,47); use=PulseCore.Preorder.fst(412,10-412,47)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Current
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10))))))
                                 ;; def=PulseCore.Preorder.fst(413,10-413,47); use=PulseCore.Preorder.fst(413,10-413,47)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(413,10-413,47); use=PulseCore.Preorder.fst(413,10-413,47)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Current
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10))))))
                                 ;; def=PulseCore.Preorder.fst(414,10-414,49); use=PulseCore.Preorder.fst(414,10-414,49)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(414,10-414,49); use=PulseCore.Preorder.fst(414,10-414,49)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Witnessed
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10))))))
                                 ;; def=PulseCore.Preorder.fst(415,10-415,49); use=PulseCore.Preorder.fst(415,10-415,49)
                                 (not
                                  ;; def=PulseCore.Preorder.fst(415,10-415,49); use=PulseCore.Preorder.fst(415,10-415,49)
                                  (and
                                   (BoxBool_proj_0
                                    (Prims.op_AmpAmp
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))
                                     (PulseCore.Preorder.uu___is_Current
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10)))))
                                   (BoxBool_proj_0
                                    (PulseCore.Preorder.uu___is_Current
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10)))))))
                                label_12)
                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                               (forall ((@x12 Term))
                                (! (implies
                                  (HasType @x12 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                  (forall ((@x13 Term))
                                   (! (implies
                                     (HasType @x13 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType @x14 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                         ;; def=PulseCore.Preorder.fst(405,14-406,47); use=PulseCore.Preorder.fst(405,14-406,47)
                                         (=
                                          (FStar.Pervasives.Native.Mktuple3
                                           uu___1801
                                           uu___1801
                                           uu___1801
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           @x3
                                           @x6
                                           @x10)
                                          (FStar.Pervasives.Native.Mktuple3
                                           uu___1801
                                           uu___1801
                                           uu___1801
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.Witnessed uu___1801 @x0 @x1 @x12)
                                           (PulseCore.Preorder.Witnessed uu___1801 @x0 @x1 @x13)
                                           (PulseCore.Preorder.Witnessed uu___1801 @x0 @x1 @x14))))
                                        ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(407,10-407,16)
                                        (and
                                         ;; def=PulseCore.Preorder.fst(407,17-407,37); use=PulseCore.Preorder.fst(407,10-407,16)
                                         (or
                                          label_13
                                          ;; def=PulseCore.Preorder.fst(407,17-407,37); use=PulseCore.Preorder.fst(407,10-407,16)
                                          (Valid
                                           ;; def=PulseCore.Preorder.fst(407,17-407,37); use=PulseCore.Preorder.fst(407,10-407,16)
                                           (FStar.PCM.composable
                                            uu___1801
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            @x8
                                            @x3
                                            @x6)))
                                         ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(407,10-407,16)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType @x15 Prims.unit)
                                             ;; def=PulseCore.Preorder.fst(407,17-407,37); use=PulseCore.Preorder.fst(407,10-407,16)
                                             (Valid
                                              ;; def=PulseCore.Preorder.fst(407,17-407,37); use=PulseCore.Preorder.fst(407,10-407,16)
                                              (FStar.PCM.composable
                                               uu___1801
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               @x8
                                               @x3
                                               @x6)))
                                            ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(407,10-407,16)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(407,10-407,16)
                                             (ApplyTT @x11 @x15)))
                                           :qid @query.18))))
                                       :qid @query.17)))
                                    :qid @query.16)))
                                 :qid @query.15))
                               (implies
                                ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                (not
                                 ;; def=PulseCore.Preorder.fst(406,10-406,47); use=PulseCore.Preorder.fst(406,10-406,47)
                                 (and
                                  (BoxBool_proj_0
                                   (Prims.op_AmpAmp
                                    (PulseCore.Preorder.uu___is_Witnessed
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10)))
                                    (PulseCore.Preorder.uu___is_Witnessed
                                     uu___1801
                                     @x0
                                     @x1
                                     (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (FStar.Pervasives.Native.Mktuple3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       @x3
                                       @x6
                                       @x10)))))
                                  (BoxBool_proj_0
                                   (PulseCore.Preorder.uu___is_Witnessed
                                    uu___1801
                                    @x0
                                    @x1
                                    (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                     uu___1801
                                     uu___1801
                                     uu___1801
                                     (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                     (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                     (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                     (FStar.Pervasives.Native.Mktuple3
                                      uu___1801
                                      uu___1801
                                      uu___1801
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                      @x3
                                      @x6
                                      @x10))))))
                                ;; def=Prims.fst(355,2-355,39); use=PulseCore.Preorder.fst(403,7-423,52)
                                (and
                                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (HasType @x12 (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                    ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (HasType @x13 PulseCore.FractionalPermission.perm)
                                       ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (HasType @x14 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                          ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                          (forall ((@x15 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x15
                                               (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                              ;; def=PulseCore.Preorder.fst(405,14-408,47); use=PulseCore.Preorder.fst(405,14-408,47)
                                              (=
                                               (FStar.Pervasives.Native.Mktuple3
                                                uu___1801
                                                uu___1801
                                                uu___1801
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                @x3
                                                @x6
                                                @x10)
                                               (FStar.Pervasives.Native.Mktuple3
                                                uu___1801
                                                uu___1801
                                                uu___1801
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.Current
                                                 uu___1801
                                                 @x0
                                                 @x1
                                                 @x12
                                                 @x13)
                                                (PulseCore.Preorder.Witnessed uu___1801 @x0 @x1 @x14)
                                                (PulseCore.Preorder.Witnessed uu___1801 @x0 @x1 @x15))))
                                             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                             (forall ((@x16 Term))
                                              (! (implies
                                                (HasType @x16 Prims.unit)
                                                ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                (Valid
                                                 ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                 (ApplyTT @x11 @x16)))
                                               :qid @query.23)))
                                            :qid @query.22)))
                                         :qid @query.21)))
                                      :qid @query.20)))
                                   :qid @query.19))
                                 (implies
                                  ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                  (not
                                   ;; def=PulseCore.Preorder.fst(408,10-408,47); use=PulseCore.Preorder.fst(408,10-408,47)
                                   (and
                                    (BoxBool_proj_0
                                     (Prims.op_AmpAmp
                                      (PulseCore.Preorder.uu___is_Current
                                       uu___1801
                                       @x0
                                       @x1
                                       (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (FStar.Pervasives.Native.Mktuple3
                                         uu___1801
                                         uu___1801
                                         uu___1801
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         @x3
                                         @x6
                                         @x10)))
                                      (PulseCore.Preorder.uu___is_Witnessed
                                       uu___1801
                                       @x0
                                       @x1
                                       (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (FStar.Pervasives.Native.Mktuple3
                                         uu___1801
                                         uu___1801
                                         uu___1801
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         @x3
                                         @x6
                                         @x10)))))
                                    (BoxBool_proj_0
                                     (PulseCore.Preorder.uu___is_Witnessed
                                      uu___1801
                                      @x0
                                      @x1
                                      (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                       uu___1801
                                       uu___1801
                                       uu___1801
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                       (FStar.Pervasives.Native.Mktuple3
                                        uu___1801
                                        uu___1801
                                        uu___1801
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                        @x3
                                        @x6
                                        @x10))))))
                                  ;; def=Prims.fst(355,2-355,39); use=PulseCore.Preorder.fst(403,7-423,52)
                                  (and
                                   ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                   (forall ((@x12 Term))
                                    (! (implies
                                      (HasType @x12 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                      (forall ((@x13 Term))
                                       (! (implies
                                         (HasType @x13 (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                         ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                         (forall ((@x14 Term))
                                          (! (implies
                                            (HasType @x14 PulseCore.FractionalPermission.perm)
                                            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                            (forall ((@x15 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x15
                                                 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                                ;; def=PulseCore.Preorder.fst(405,14-409,47); use=PulseCore.Preorder.fst(405,14-409,47)
                                                (=
                                                 (FStar.Pervasives.Native.Mktuple3
                                                  uu___1801
                                                  uu___1801
                                                  uu___1801
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  @x3
                                                  @x6
                                                  @x10)
                                                 (FStar.Pervasives.Native.Mktuple3
                                                  uu___1801
                                                  uu___1801
                                                  uu___1801
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.Witnessed
                                                   uu___1801
                                                   @x0
                                                   @x1
                                                   @x12)
                                                  (PulseCore.Preorder.Current
                                                   uu___1801
                                                   @x0
                                                   @x1
                                                   @x13
                                                   @x14)
                                                  (PulseCore.Preorder.Witnessed
                                                   uu___1801
                                                   @x0
                                                   @x1
                                                   @x15))))
                                               ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (HasType @x16 Prims.unit)
                                                  ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                  (Valid
                                                   ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                   (ApplyTT @x11 @x16)))
                                                 :qid @query.28)))
                                              :qid @query.27)))
                                           :qid @query.26)))
                                        :qid @query.25)))
                                     :qid @query.24))
                                   (implies
                                    ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                    (not
                                     ;; def=PulseCore.Preorder.fst(409,10-409,47); use=PulseCore.Preorder.fst(409,10-409,47)
                                     (and
                                      (BoxBool_proj_0
                                       (Prims.op_AmpAmp
                                        (PulseCore.Preorder.uu___is_Witnessed
                                         uu___1801
                                         @x0
                                         @x1
                                         (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                          uu___1801
                                          uu___1801
                                          uu___1801
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (FStar.Pervasives.Native.Mktuple3
                                           uu___1801
                                           uu___1801
                                           uu___1801
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           @x3
                                           @x6
                                           @x10)))
                                        (PulseCore.Preorder.uu___is_Current
                                         uu___1801
                                         @x0
                                         @x1
                                         (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                          uu___1801
                                          uu___1801
                                          uu___1801
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (FStar.Pervasives.Native.Mktuple3
                                           uu___1801
                                           uu___1801
                                           uu___1801
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           @x3
                                           @x6
                                           @x10)))))
                                      (BoxBool_proj_0
                                       (PulseCore.Preorder.uu___is_Witnessed
                                        uu___1801
                                        @x0
                                        @x1
                                        (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                         uu___1801
                                         uu___1801
                                         uu___1801
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                         (FStar.Pervasives.Native.Mktuple3
                                          uu___1801
                                          uu___1801
                                          uu___1801
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                          @x3
                                          @x6
                                          @x10))))))
                                    ;; def=Prims.fst(355,2-355,39); use=PulseCore.Preorder.fst(403,7-423,52)
                                    (and
                                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (HasType @x12 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                        ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (HasType @x13 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (HasType
                                               @x14
                                               (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                              ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                              (forall ((@x15 Term))
                                               (! (implies
                                                 (and
                                                  (HasType @x15 PulseCore.FractionalPermission.perm)
                                                  ;; def=PulseCore.Preorder.fst(405,14-410,47); use=PulseCore.Preorder.fst(405,14-410,47)
                                                  (=
                                                   (FStar.Pervasives.Native.Mktuple3
                                                    uu___1801
                                                    uu___1801
                                                    uu___1801
                                                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                    @x3
                                                    @x6
                                                    @x10)
                                                   (FStar.Pervasives.Native.Mktuple3
                                                    uu___1801
                                                    uu___1801
                                                    uu___1801
                                                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                    (PulseCore.Preorder.Witnessed
                                                     uu___1801
                                                     @x0
                                                     @x1
                                                     @x12)
                                                    (PulseCore.Preorder.Witnessed
                                                     uu___1801
                                                     @x0
                                                     @x1
                                                     @x13)
                                                    (PulseCore.Preorder.Current
                                                     uu___1801
                                                     @x0
                                                     @x1
                                                     @x14
                                                     @x15))))
                                                 ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(411,10-411,16)
                                                 (and
                                                  ;; def=PulseCore.Preorder.fst(411,17-411,37); use=PulseCore.Preorder.fst(411,10-411,16)
                                                  (or
                                                   label_14
                                                   ;; def=PulseCore.Preorder.fst(411,17-411,37); use=PulseCore.Preorder.fst(411,10-411,16)
                                                   (Valid
                                                    ;; def=PulseCore.Preorder.fst(411,17-411,37); use=PulseCore.Preorder.fst(411,10-411,16)
                                                    (FStar.PCM.composable
                                                     uu___1801
                                                     (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                     @x8
                                                     @x3
                                                     @x6)))
                                                  ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(411,10-411,16)
                                                  (forall ((@x16 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x16 Prims.unit)
                                                      ;; def=PulseCore.Preorder.fst(411,17-411,37); use=PulseCore.Preorder.fst(411,10-411,16)
                                                      (Valid
                                                       ;; def=PulseCore.Preorder.fst(411,17-411,37); use=PulseCore.Preorder.fst(411,10-411,16)
                                                       (FStar.PCM.composable
                                                        uu___1801
                                                        (PulseCore.Preorder.history
                                                         uu___1801
                                                         @x0
                                                         @x1)
                                                        @x8
                                                        @x3
                                                        @x6)))
                                                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(411,10-411,16)
                                                     (Valid
                                                      ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(411,10-411,16)
                                                      (ApplyTT @x11 @x16)))
                                                    :qid @query.33))))
                                                :qid @query.32)))
                                             :qid @query.31)))
                                          :qid @query.30)))
                                       :qid @query.29))
                                     (implies
                                      ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                      (not
                                       ;; def=PulseCore.Preorder.fst(410,10-410,47); use=PulseCore.Preorder.fst(410,10-410,47)
                                       (and
                                        (BoxBool_proj_0
                                         (Prims.op_AmpAmp
                                          (PulseCore.Preorder.uu___is_Witnessed
                                           uu___1801
                                           @x0
                                           @x1
                                           (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                            uu___1801
                                            uu___1801
                                            uu___1801
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (FStar.Pervasives.Native.Mktuple3
                                             uu___1801
                                             uu___1801
                                             uu___1801
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             @x3
                                             @x6
                                             @x10)))
                                          (PulseCore.Preorder.uu___is_Witnessed
                                           uu___1801
                                           @x0
                                           @x1
                                           (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                            uu___1801
                                            uu___1801
                                            uu___1801
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (FStar.Pervasives.Native.Mktuple3
                                             uu___1801
                                             uu___1801
                                             uu___1801
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             @x3
                                             @x6
                                             @x10)))))
                                        (BoxBool_proj_0
                                         (PulseCore.Preorder.uu___is_Current
                                          uu___1801
                                          @x0
                                          @x1
                                          (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                           uu___1801
                                           uu___1801
                                           uu___1801
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                           (FStar.Pervasives.Native.Mktuple3
                                            uu___1801
                                            uu___1801
                                            uu___1801
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                            @x3
                                            @x6
                                            @x10))))))
                                      ;; def=Prims.fst(355,2-355,39); use=PulseCore.Preorder.fst(403,7-423,52)
                                      (and
                                       ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                       (forall ((@x12 Term))
                                        (! (implies
                                          (HasType @x12 (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                          ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                          (forall ((@x13 Term))
                                           (! (implies
                                             (HasType @x13 PulseCore.FractionalPermission.perm)
                                             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                             (forall ((@x14 Term))
                                              (! (implies
                                                (HasType
                                                 @x14
                                                 (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                                ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                (forall ((@x15 Term))
                                                 (! (implies
                                                   (HasType
                                                    @x15
                                                    (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                                   ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                   (forall ((@x16 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x16
                                                        PulseCore.FractionalPermission.perm)
                                                       ;; def=PulseCore.Preorder.fst(405,14-412,47); use=PulseCore.Preorder.fst(405,14-412,47)
                                                       (=
                                                        (FStar.Pervasives.Native.Mktuple3
                                                         uu___1801
                                                         uu___1801
                                                         uu___1801
                                                         (PulseCore.Preorder.history
                                                          uu___1801
                                                          @x0
                                                          @x1)
                                                         (PulseCore.Preorder.history
                                                          uu___1801
                                                          @x0
                                                          @x1)
                                                         (PulseCore.Preorder.history
                                                          uu___1801
                                                          @x0
                                                          @x1)
                                                         @x3
                                                         @x6
                                                         @x10)
                                                        (FStar.Pervasives.Native.Mktuple3
                                                         uu___1801
                                                         uu___1801
                                                         uu___1801
                                                         (PulseCore.Preorder.history
                                                          uu___1801
                                                          @x0
                                                          @x1)
                                                         (PulseCore.Preorder.history
                                                          uu___1801
                                                          @x0
                                                          @x1)
                                                         (PulseCore.Preorder.history
                                                          uu___1801
                                                          @x0
                                                          @x1)
                                                         (PulseCore.Preorder.Current
                                                          uu___1801
                                                          @x0
                                                          @x1
                                                          @x12
                                                          @x13)
                                                         (PulseCore.Preorder.Witnessed
                                                          uu___1801
                                                          @x0
                                                          @x1
                                                          @x14)
                                                         (PulseCore.Preorder.Current
                                                          uu___1801
                                                          @x0
                                                          @x1
                                                          @x15
                                                          @x16))))
                                                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                      (forall ((@x17 Term))
                                                       (! (implies
                                                         (HasType @x17 Prims.unit)
                                                         ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                         (Valid
                                                          ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                          (ApplyTT @x11 @x17)))
                                                        :qid @query.39)))
                                                     :qid @query.38)))
                                                  :qid @query.37)))
                                               :qid @query.36)))
                                            :qid @query.35)))
                                         :qid @query.34))
                                       (implies
                                        ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                        (not
                                         ;; def=PulseCore.Preorder.fst(412,10-412,47); use=PulseCore.Preorder.fst(412,10-412,47)
                                         (and
                                          (BoxBool_proj_0
                                           (Prims.op_AmpAmp
                                            (PulseCore.Preorder.uu___is_Current
                                             uu___1801
                                             @x0
                                             @x1
                                             (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                              uu___1801
                                              uu___1801
                                              uu___1801
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (FStar.Pervasives.Native.Mktuple3
                                               uu___1801
                                               uu___1801
                                               uu___1801
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               @x3
                                               @x6
                                               @x10)))
                                            (PulseCore.Preorder.uu___is_Witnessed
                                             uu___1801
                                             @x0
                                             @x1
                                             (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                              uu___1801
                                              uu___1801
                                              uu___1801
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (FStar.Pervasives.Native.Mktuple3
                                               uu___1801
                                               uu___1801
                                               uu___1801
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               @x3
                                               @x6
                                               @x10)))))
                                          (BoxBool_proj_0
                                           (PulseCore.Preorder.uu___is_Current
                                            uu___1801
                                            @x0
                                            @x1
                                            (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                             uu___1801
                                             uu___1801
                                             uu___1801
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                             (FStar.Pervasives.Native.Mktuple3
                                              uu___1801
                                              uu___1801
                                              uu___1801
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                              @x3
                                              @x6
                                              @x10))))))
                                        ;; def=Prims.fst(355,2-355,39); use=PulseCore.Preorder.fst(403,7-423,52)
                                        (and
                                         ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                         (forall ((@x12 Term))
                                          (! (implies
                                            (HasType
                                             @x12
                                             (PulseCore.Preorder.hist uu___1801 @x0 @x1))
                                            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                            (forall ((@x13 Term))
                                             (! (implies
                                               (HasType
                                                @x13
                                                (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (HasType @x14 PulseCore.FractionalPermission.perm)
                                                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (HasType
                                                      @x15
                                                      (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x16
                                                          PulseCore.FractionalPermission.perm)
                                                         ;; def=PulseCore.Preorder.fst(405,14-413,47); use=PulseCore.Preorder.fst(405,14-413,47)
                                                         (=
                                                          (FStar.Pervasives.Native.Mktuple3
                                                           uu___1801
                                                           uu___1801
                                                           uu___1801
                                                           (PulseCore.Preorder.history
                                                            uu___1801
                                                            @x0
                                                            @x1)
                                                           (PulseCore.Preorder.history
                                                            uu___1801
                                                            @x0
                                                            @x1)
                                                           (PulseCore.Preorder.history
                                                            uu___1801
                                                            @x0
                                                            @x1)
                                                           @x3
                                                           @x6
                                                           @x10)
                                                          (FStar.Pervasives.Native.Mktuple3
                                                           uu___1801
                                                           uu___1801
                                                           uu___1801
                                                           (PulseCore.Preorder.history
                                                            uu___1801
                                                            @x0
                                                            @x1)
                                                           (PulseCore.Preorder.history
                                                            uu___1801
                                                            @x0
                                                            @x1)
                                                           (PulseCore.Preorder.history
                                                            uu___1801
                                                            @x0
                                                            @x1)
                                                           (PulseCore.Preorder.Witnessed
                                                            uu___1801
                                                            @x0
                                                            @x1
                                                            @x12)
                                                           (PulseCore.Preorder.Current
                                                            uu___1801
                                                            @x0
                                                            @x1
                                                            @x13
                                                            @x14)
                                                           (PulseCore.Preorder.Current
                                                            uu___1801
                                                            @x0
                                                            @x1
                                                            @x15
                                                            @x16))))
                                                        ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                        (forall ((@x17 Term))
                                                         (! (implies
                                                           (HasType @x17 Prims.unit)
                                                           ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                           (Valid
                                                            ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                            (ApplyTT @x11 @x17)))
                                                          :qid @query.45)))
                                                       :qid @query.44)))
                                                    :qid @query.43)))
                                                 :qid @query.42)))
                                              :qid @query.41)))
                                           :qid @query.40))
                                         (implies
                                          ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                          (not
                                           ;; def=PulseCore.Preorder.fst(413,10-413,47); use=PulseCore.Preorder.fst(413,10-413,47)
                                           (and
                                            (BoxBool_proj_0
                                             (Prims.op_AmpAmp
                                              (PulseCore.Preorder.uu___is_Witnessed
                                               uu___1801
                                               @x0
                                               @x1
                                               (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                                uu___1801
                                                uu___1801
                                                uu___1801
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (FStar.Pervasives.Native.Mktuple3
                                                 uu___1801
                                                 uu___1801
                                                 uu___1801
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 @x3
                                                 @x6
                                                 @x10)))
                                              (PulseCore.Preorder.uu___is_Current
                                               uu___1801
                                               @x0
                                               @x1
                                               (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                                uu___1801
                                                uu___1801
                                                uu___1801
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (FStar.Pervasives.Native.Mktuple3
                                                 uu___1801
                                                 uu___1801
                                                 uu___1801
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 @x3
                                                 @x6
                                                 @x10)))))
                                            (BoxBool_proj_0
                                             (PulseCore.Preorder.uu___is_Current
                                              uu___1801
                                              @x0
                                              @x1
                                              (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                               uu___1801
                                               uu___1801
                                               uu___1801
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                               (FStar.Pervasives.Native.Mktuple3
                                                uu___1801
                                                uu___1801
                                                uu___1801
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                @x3
                                                @x6
                                                @x10))))))
                                          ;; def=Prims.fst(355,2-355,39); use=PulseCore.Preorder.fst(403,7-423,52)
                                          (and
                                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                           (forall ((@x12 Term))
                                            (! (implies
                                              (HasType
                                               @x12
                                               (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                              ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                              (forall ((@x13 Term))
                                               (! (implies
                                                 (HasType @x13 PulseCore.FractionalPermission.perm)
                                                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                 (forall ((@x14 Term))
                                                  (! (implies
                                                    (HasType
                                                     @x14
                                                     (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                                    ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                    (forall ((@x15 Term))
                                                     (! (implies
                                                       (HasType
                                                        @x15
                                                        PulseCore.FractionalPermission.perm)
                                                       ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                       (forall ((@x16 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType
                                                            @x16
                                                            (PulseCore.Preorder.hist
                                                             uu___1801
                                                             @x0
                                                             @x1))
                                                           ;; def=PulseCore.Preorder.fst(405,14-414,49); use=PulseCore.Preorder.fst(405,14-414,49)
                                                           (=
                                                            (FStar.Pervasives.Native.Mktuple3
                                                             uu___1801
                                                             uu___1801
                                                             uu___1801
                                                             (PulseCore.Preorder.history
                                                              uu___1801
                                                              @x0
                                                              @x1)
                                                             (PulseCore.Preorder.history
                                                              uu___1801
                                                              @x0
                                                              @x1)
                                                             (PulseCore.Preorder.history
                                                              uu___1801
                                                              @x0
                                                              @x1)
                                                             @x3
                                                             @x6
                                                             @x10)
                                                            (FStar.Pervasives.Native.Mktuple3
                                                             uu___1801
                                                             uu___1801
                                                             uu___1801
                                                             (PulseCore.Preorder.history
                                                              uu___1801
                                                              @x0
                                                              @x1)
                                                             (PulseCore.Preorder.history
                                                              uu___1801
                                                              @x0
                                                              @x1)
                                                             (PulseCore.Preorder.history
                                                              uu___1801
                                                              @x0
                                                              @x1)
                                                             (PulseCore.Preorder.Current
                                                              uu___1801
                                                              @x0
                                                              @x1
                                                              @x12
                                                              @x13)
                                                             (PulseCore.Preorder.Current
                                                              uu___1801
                                                              @x0
                                                              @x1
                                                              @x14
                                                              @x15)
                                                             (PulseCore.Preorder.Witnessed
                                                              uu___1801
                                                              @x0
                                                              @x1
                                                              @x16))))
                                                          ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                          (and
                                                           ;; def=PulseCore.Preorder.fst(415,52-423,52); use=PulseCore.Preorder.fst(415,52-423,52)
                                                           (forall ((@x17 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x17
                                                                (PulseCore.Preorder.history
                                                                 uu___1801
                                                                 @x0
                                                                 @x1))
                                                               ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(416,50-416,78)
                                                               (Valid
                                                                ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(416,50-416,78)
                                                                (FStar.PCM.composable
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 @x8
                                                                 @x3
                                                                 @x17)))
                                                              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                              (or
                                                               label_15
                                                               ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(416,50-416,78)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(416,50-416,78)
                                                                (FStar.PCM.composable
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 @x8
                                                                 @x17
                                                                 @x3))))
                                                             :qid @query.51))
                                                           ;; def=PulseCore.Preorder.fst(403,7-423,52); use=PulseCore.Preorder.fst(403,7-423,52)
                                                           (forall ((@x17 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x17
                                                                (PulseCore.Preorder.history
                                                                 uu___1801
                                                                 @x0
                                                                 @x1))
                                                               ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                               (Valid
                                                                ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                                (FStar.PCM.composable
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 @x8
                                                                 @x3
                                                                 @x17)))
                                                              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                              (or
                                                               label_16
                                                               ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                                (FStar.PCM.composable
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 @x8
                                                                 @x17
                                                                 @x3))))
                                                             :qid @query.52))
                                                           ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.Preorder.fst(417,40-417,85)
                                                           (or
                                                            label_17
                                                            ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.Preorder.fst(417,40-417,85)
                                                            (exists ((@x17 Term))
                                                             (! (and
                                                               (HasType
                                                                @x17
                                                                (PulseCore.Preorder.history
                                                                 uu___1801
                                                                 @x0
                                                                 @x1))
                                                               ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                               (Valid
                                                                ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                                (FStar.PCM.composable
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 @x8
                                                                 @x3
                                                                 @x17))
                                                               ;; def=PulseCore.Preorder.fst(417,66-417,85); use=PulseCore.Preorder.fst(417,66-417,85)
                                                               (=
                                                                (FStar.PCM.op
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 @x8
                                                                 @x17
                                                                 @x3)
                                                                @x6))
                                                              :qid @query.53)))
                                                           ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                           (forall ((@x17 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x17
                                                                (Tm_refine_5903a7f483582296f9ebfff99b76ca5b
                                                                 uu___1801
                                                                 @x0
                                                                 @x1))
                                                               ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=PulseCore.Preorder.fst(403,7-423,52)
                                                               (=
                                                                (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                 uu___1801
                                                                 @x0
                                                                 @x1
                                                                 @x8
                                                                 @x3
                                                                 @x6)
                                                                @x17))
                                                              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                              (forall ((@x18 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x18
                                                                   (Tm_refine_0da5c519ebf2847467daafc648582d9c
                                                                    uu___1801
                                                                    @x0
                                                                    @x1
                                                                    @x8
                                                                    @x3
                                                                    @x6))
                                                                  ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.Preorder.fst(416,22-417,86)
                                                                  (=
                                                                   (FStar.IndefiniteDescription.indefinite_description_ghost
                                                                    uu___1801
                                                                    (PulseCore.Preorder.history
                                                                     uu___1801
                                                                     @x0
                                                                     @x1)
                                                                    (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                     uu___1801
                                                                     @x0
                                                                     @x1
                                                                     @x8
                                                                     @x3
                                                                     @x6))
                                                                   @x18))
                                                                 ;; def=Prims.fst(322,2-322,58); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                 (forall ((@x19 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x19
                                                                      (Tm_refine_0da5c519ebf2847467daafc648582d9c
                                                                       uu___1801
                                                                       @x0
                                                                       @x1
                                                                       @x8
                                                                       @x3
                                                                       @x6))
                                                                     ;; def=Prims.fst(322,26-322,41); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                     (=
                                                                      @x19
                                                                      (FStar.IndefiniteDescription.indefinite_description_ghost
                                                                       uu___1801
                                                                       (PulseCore.Preorder.history
                                                                        uu___1801
                                                                        @x0
                                                                        @x1)
                                                                       (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                        uu___1801
                                                                        @x0
                                                                        @x1
                                                                        @x8
                                                                        @x3
                                                                        @x6)))
                                                                     ;; def=PulseCore.Preorder.fst(416,14-417,86); use=PulseCore.Preorder.fst(416,14-417,86)
                                                                     (=
                                                                      (FStar.IndefiniteDescription.indefinite_description_ghost
                                                                       uu___1801
                                                                       (PulseCore.Preorder.history
                                                                        uu___1801
                                                                        @x0
                                                                        @x1)
                                                                       (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                        uu___1801
                                                                        @x0
                                                                        @x1
                                                                        @x8
                                                                        @x3
                                                                        @x6))
                                                                      @x19))
                                                                    ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                    (forall ((@x20 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x20
                                                                         (Prims.pure_post
                                                                          U_zero
                                                                          Prims.unit))
                                                                        ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                        (forall ((@x21 Term))
                                                                         (! (implies
                                                                           ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                           (Valid
                                                                            ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                            (ApplyTT @x11 @x21))
                                                                           ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                           (Valid
                                                                            ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                            (ApplyTT @x20 @x21)))
                                                                          :weight 0
                                                                          :pattern
                                                                           ((ApplyTT @x20 @x21))
                                                                          :qid @query.58)))
                                                                       ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                       (and
                                                                        (implies
                                                                         ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                         (and
                                                                          ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                          (not
                                                                           ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                           (BoxBool_proj_0
                                                                            (PulseCore.Preorder.uu___is_Current
                                                                             uu___1801
                                                                             @x0
                                                                             @x1
                                                                             @x19)))
                                                                          ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                          (not
                                                                           ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                           (BoxBool_proj_0
                                                                            (PulseCore.Preorder.uu___is_Witnessed
                                                                             uu___1801
                                                                             @x0
                                                                             @x1
                                                                             @x19))))
                                                                         label_18)
                                                                        ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                        (forall ((@x21 Term))
                                                                         (! (implies
                                                                           (HasType
                                                                            @x21
                                                                            (PulseCore.Preorder.vhist
                                                                             uu___1801
                                                                             @x0
                                                                             @x1))
                                                                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                           (forall ((@x22 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x22
                                                                                PulseCore.FractionalPermission.perm)
                                                                               ;; def=PulseCore.Preorder.fst(416,14-419,24); use=PulseCore.Preorder.fst(418,16-419,24)
                                                                               (=
                                                                                @x19
                                                                                (PulseCore.Preorder.Current
                                                                                 uu___1801
                                                                                 @x0
                                                                                 @x1
                                                                                 @x21
                                                                                 @x22)))
                                                                              ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                              (forall ((@x23 Term))
                                                                               (! (implies
                                                                                 (HasType
                                                                                  @x23
                                                                                  Prims.unit)
                                                                                 ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                                 (Valid
                                                                                  ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                                  (ApplyTT @x20 @x23)))
                                                                                :qid @query.61)))
                                                                             :qid @query.60)))
                                                                          :qid @query.59))
                                                                        (implies
                                                                         ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                         (not
                                                                          ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                          (BoxBool_proj_0
                                                                           (PulseCore.Preorder.uu___is_Current
                                                                            uu___1801
                                                                            @x0
                                                                            @x1
                                                                            @x19)))
                                                                         ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                         (forall ((@x21 Term))
                                                                          (! (implies
                                                                            (and
                                                                             (HasType
                                                                              @x21
                                                                              (PulseCore.Preorder.hist
                                                                               uu___1801
                                                                               @x0
                                                                               @x1))
                                                                             ;; def=PulseCore.Preorder.fst(416,14-420,24); use=PulseCore.Preorder.fst(418,16-420,24)
                                                                             (=
                                                                              @x19
                                                                              (PulseCore.Preorder.Witnessed
                                                                               uu___1801
                                                                               @x0
                                                                               @x1
                                                                               @x21)))
                                                                            ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                            (and
                                                                             ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                             (or
                                                                              label_19
                                                                              ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                              (Valid
                                                                               ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (PulseCore.Preorder.extends@tok
                                                                                    uu___1801)
                                                                                   @x0)
                                                                                  @x1)
                                                                                 @x12)
                                                                                @x21)))
                                                                             ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                             (forall ((@x22 Term))
                                                                              (! (implies
                                                                                (and
                                                                                 (HasType
                                                                                  @x22
                                                                                  Prims.unit)
                                                                                 ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                 (Valid
                                                                                  ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (PulseCore.Preorder.extends@tok
                                                                                       uu___1801)
                                                                                      @x0)
                                                                                     @x1)
                                                                                    @x12)
                                                                                   @x21)))
                                                                                ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                (and
                                                                                 ;; def=PulseCore.Preorder.fst(422,19-422,29); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                 (or
                                                                                  label_20
                                                                                  ;; def=PulseCore.Preorder.fst(422,19-422,29); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                  (= @x12 @x14))
                                                                                 ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                 (forall
                                                                                   ((@x23 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x23
                                                                                      Prims.unit)
                                                                                     ;; def=PulseCore.Preorder.fst(422,19-422,29); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                     (= @x12 @x14))
                                                                                    ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                    (and
                                                                                     ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                     (or
                                                                                      label_21
                                                                                      ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                      (Valid
                                                                                       ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                       (FStar.PCM.composable
                                                                                        uu___1801
                                                                                        (PulseCore.Preorder.history
                                                                                         uu___1801
                                                                                         @x0
                                                                                         @x1)
                                                                                        @x8
                                                                                        @x3
                                                                                        (PulseCore.Preorder.Witnessed
                                                                                         uu___1801
                                                                                         @x0
                                                                                         @x1
                                                                                         @x14))))
                                                                                     ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                     (forall
                                                                                       ((@x24 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x24
                                                                                          Prims.unit)
                                                                                         ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                         (Valid
                                                                                          ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                          (FStar.PCM.composable
                                                                                           uu___1801
                                                                                           (PulseCore.Preorder.history
                                                                                            uu___1801
                                                                                            @x0
                                                                                            @x1)
                                                                                           @x8
                                                                                           @x3
                                                                                           (PulseCore.Preorder.Witnessed
                                                                                            uu___1801
                                                                                            @x0
                                                                                            @x1
                                                                                            @x14))))
                                                                                        ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                        (Valid
                                                                                         ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                         (ApplyTT
                                                                                          @x20
                                                                                          @x24)))
                                                                                       :qid
                                                                                        @query.65))))
                                                                                   :qid @query.64))))
                                                                               :qid @query.63))))
                                                                           :qid @query.62)))))
                                                                      :qid @query.57)))
                                                                   :qid @query.56)))
                                                                :qid @query.55)))
                                                             :qid @query.54))))
                                                         :qid @query.50)))
                                                      :qid @query.49)))
                                                   :qid @query.48)))
                                                :qid @query.47)))
                                             :qid @query.46))
                                           (implies
                                            ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                            (not
                                             ;; def=PulseCore.Preorder.fst(414,10-414,49); use=PulseCore.Preorder.fst(414,10-414,49)
                                             (and
                                              (BoxBool_proj_0
                                               (Prims.op_AmpAmp
                                                (PulseCore.Preorder.uu___is_Current
                                                 uu___1801
                                                 @x0
                                                 @x1
                                                 (FStar.Pervasives.Native.__proj__Mktuple3__item___1
                                                  uu___1801
                                                  uu___1801
                                                  uu___1801
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (FStar.Pervasives.Native.Mktuple3
                                                   uu___1801
                                                   uu___1801
                                                   uu___1801
                                                   (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                   (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                   (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                   @x3
                                                   @x6
                                                   @x10)))
                                                (PulseCore.Preorder.uu___is_Current
                                                 uu___1801
                                                 @x0
                                                 @x1
                                                 (FStar.Pervasives.Native.__proj__Mktuple3__item___2
                                                  uu___1801
                                                  uu___1801
                                                  uu___1801
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (FStar.Pervasives.Native.Mktuple3
                                                   uu___1801
                                                   uu___1801
                                                   uu___1801
                                                   (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                   (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                   (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                   @x3
                                                   @x6
                                                   @x10)))))
                                              (BoxBool_proj_0
                                               (PulseCore.Preorder.uu___is_Witnessed
                                                uu___1801
                                                @x0
                                                @x1
                                                (FStar.Pervasives.Native.__proj__Mktuple3__item___3
                                                 uu___1801
                                                 uu___1801
                                                 uu___1801
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                 (FStar.Pervasives.Native.Mktuple3
                                                  uu___1801
                                                  uu___1801
                                                  uu___1801
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  (PulseCore.Preorder.history uu___1801 @x0 @x1)
                                                  @x3
                                                  @x6
                                                  @x10))))))
                                            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                            (forall ((@x12 Term))
                                             (! (implies
                                               (HasType
                                                @x12
                                                (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                               (forall ((@x13 Term))
                                                (! (implies
                                                  (HasType @x13 PulseCore.FractionalPermission.perm)
                                                  ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                  (forall ((@x14 Term))
                                                   (! (implies
                                                     (HasType
                                                      @x14
                                                      (PulseCore.Preorder.vhist uu___1801 @x0 @x1))
                                                     ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                     (forall ((@x15 Term))
                                                      (! (implies
                                                        (HasType
                                                         @x15
                                                         PulseCore.FractionalPermission.perm)
                                                        ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                        (forall ((@x16 Term))
                                                         (! (implies
                                                           (HasType
                                                            @x16
                                                            (PulseCore.Preorder.vhist
                                                             uu___1801
                                                             @x0
                                                             @x1))
                                                           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                           (forall ((@x17 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType
                                                                @x17
                                                                PulseCore.FractionalPermission.perm)
                                                               ;; def=PulseCore.Preorder.fst(405,14-415,49); use=PulseCore.Preorder.fst(405,14-415,49)
                                                               (=
                                                                (FStar.Pervasives.Native.Mktuple3
                                                                 uu___1801
                                                                 uu___1801
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 @x3
                                                                 @x6
                                                                 @x10)
                                                                (FStar.Pervasives.Native.Mktuple3
                                                                 uu___1801
                                                                 uu___1801
                                                                 uu___1801
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 (PulseCore.Preorder.history
                                                                  uu___1801
                                                                  @x0
                                                                  @x1)
                                                                 (PulseCore.Preorder.Current
                                                                  uu___1801
                                                                  @x0
                                                                  @x1
                                                                  @x12
                                                                  @x13)
                                                                 (PulseCore.Preorder.Current
                                                                  uu___1801
                                                                  @x0
                                                                  @x1
                                                                  @x14
                                                                  @x15)
                                                                 (PulseCore.Preorder.Current
                                                                  uu___1801
                                                                  @x0
                                                                  @x1
                                                                  @x16
                                                                  @x17))))
                                                              ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                              (and
                                                               ;; def=PulseCore.Preorder.fst(415,52-423,52); use=PulseCore.Preorder.fst(415,52-423,52)
                                                               (forall ((@x18 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x18
                                                                    (PulseCore.Preorder.history
                                                                     uu___1801
                                                                     @x0
                                                                     @x1))
                                                                   ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(416,50-416,78)
                                                                   (Valid
                                                                    ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(416,50-416,78)
                                                                    (FStar.PCM.composable
                                                                     uu___1801
                                                                     (PulseCore.Preorder.history
                                                                      uu___1801
                                                                      @x0
                                                                      @x1)
                                                                     @x8
                                                                     @x3
                                                                     @x18)))
                                                                  ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                                  (or
                                                                   label_22
                                                                   ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(416,50-416,78)
                                                                   (Valid
                                                                    ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(416,50-416,78)
                                                                    (FStar.PCM.composable
                                                                     uu___1801
                                                                     (PulseCore.Preorder.history
                                                                      uu___1801
                                                                      @x0
                                                                      @x1)
                                                                     @x8
                                                                     @x18
                                                                     @x3))))
                                                                 :qid @query.72))
                                                               ;; def=PulseCore.Preorder.fst(403,7-423,52); use=PulseCore.Preorder.fst(403,7-423,52)
                                                               (forall ((@x18 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x18
                                                                    (PulseCore.Preorder.history
                                                                     uu___1801
                                                                     @x0
                                                                     @x1))
                                                                   ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                                   (Valid
                                                                    ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                                    (FStar.PCM.composable
                                                                     uu___1801
                                                                     (PulseCore.Preorder.history
                                                                      uu___1801
                                                                      @x0
                                                                      @x1)
                                                                     @x8
                                                                     @x3
                                                                     @x18)))
                                                                  ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                                  (or
                                                                   label_23
                                                                   ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                                   (Valid
                                                                    ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(417,79-417,80)
                                                                    (FStar.PCM.composable
                                                                     uu___1801
                                                                     (PulseCore.Preorder.history
                                                                      uu___1801
                                                                      @x0
                                                                      @x1)
                                                                     @x8
                                                                     @x18
                                                                     @x3))))
                                                                 :qid @query.73))
                                                               ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.Preorder.fst(417,40-417,85)
                                                               (or
                                                                label_24
                                                                ;; def=FStar.IndefiniteDescription.fsti(29,61-29,74); use=PulseCore.Preorder.fst(417,40-417,85)
                                                                (exists ((@x18 Term))
                                                                 (! (and
                                                                   (HasType
                                                                    @x18
                                                                    (PulseCore.Preorder.history
                                                                     uu___1801
                                                                     @x0
                                                                     @x1))
                                                                   ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                                   (Valid
                                                                    ;; def=PulseCore.Preorder.fst(417,40-417,62); use=PulseCore.Preorder.fst(417,40-417,62)
                                                                    (FStar.PCM.composable
                                                                     uu___1801
                                                                     (PulseCore.Preorder.history
                                                                      uu___1801
                                                                      @x0
                                                                      @x1)
                                                                     @x8
                                                                     @x3
                                                                     @x18))
                                                                   ;; def=PulseCore.Preorder.fst(417,66-417,85); use=PulseCore.Preorder.fst(417,66-417,85)
                                                                   (=
                                                                    (FStar.PCM.op
                                                                     uu___1801
                                                                     (PulseCore.Preorder.history
                                                                      uu___1801
                                                                      @x0
                                                                      @x1)
                                                                     @x8
                                                                     @x18
                                                                     @x3)
                                                                    @x6))
                                                                  :qid @query.74)))
                                                               ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                               (forall ((@x18 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType
                                                                    @x18
                                                                    (Tm_refine_5903a7f483582296f9ebfff99b76ca5b
                                                                     uu___1801
                                                                     @x0
                                                                     @x1))
                                                                   ;; def=FStar.IndefiniteDescription.fsti(29,44-29,45); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                   (=
                                                                    (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                     uu___1801
                                                                     @x0
                                                                     @x1
                                                                     @x8
                                                                     @x3
                                                                     @x6)
                                                                    @x18))
                                                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                  (forall ((@x19 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType
                                                                       @x19
                                                                       (Tm_refine_0da5c519ebf2847467daafc648582d9c
                                                                        uu___1801
                                                                        @x0
                                                                        @x1
                                                                        @x8
                                                                        @x3
                                                                        @x6))
                                                                      ;; def=FStar.IndefiniteDescription.fsti(30,9-30,23); use=PulseCore.Preorder.fst(416,22-417,86)
                                                                      (=
                                                                       (FStar.IndefiniteDescription.indefinite_description_ghost
                                                                        uu___1801
                                                                        (PulseCore.Preorder.history
                                                                         uu___1801
                                                                         @x0
                                                                         @x1)
                                                                        (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                         uu___1801
                                                                         @x0
                                                                         @x1
                                                                         @x8
                                                                         @x3
                                                                         @x6))
                                                                       @x19))
                                                                     ;; def=Prims.fst(322,2-322,58); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                     (forall ((@x20 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType
                                                                          @x20
                                                                          (Tm_refine_0da5c519ebf2847467daafc648582d9c
                                                                           uu___1801
                                                                           @x0
                                                                           @x1
                                                                           @x8
                                                                           @x3
                                                                           @x6))
                                                                         ;; def=Prims.fst(322,26-322,41); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                         (=
                                                                          @x20
                                                                          (FStar.IndefiniteDescription.indefinite_description_ghost
                                                                           uu___1801
                                                                           (PulseCore.Preorder.history
                                                                            uu___1801
                                                                            @x0
                                                                            @x1)
                                                                           (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                            uu___1801
                                                                            @x0
                                                                            @x1
                                                                            @x8
                                                                            @x3
                                                                            @x6)))
                                                                         ;; def=PulseCore.Preorder.fst(416,14-417,86); use=PulseCore.Preorder.fst(416,14-417,86)
                                                                         (=
                                                                          (FStar.IndefiniteDescription.indefinite_description_ghost
                                                                           uu___1801
                                                                           (PulseCore.Preorder.history
                                                                            uu___1801
                                                                            @x0
                                                                            @x1)
                                                                           (Tm_abs_759f1bd4e9b9c5a847539f103183fd2d
                                                                            uu___1801
                                                                            @x0
                                                                            @x1
                                                                            @x8
                                                                            @x3
                                                                            @x6))
                                                                          @x20))
                                                                        ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                        (forall ((@x21 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x21
                                                                             (Prims.pure_post
                                                                              U_zero
                                                                              Prims.unit))
                                                                            ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                            (forall ((@x22 Term))
                                                                             (! (implies
                                                                               ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                               (Valid
                                                                                ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                                (ApplyTT @x11 @x22))
                                                                               ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                               (Valid
                                                                                ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                                (ApplyTT @x21 @x22)))
                                                                              :weight 0
                                                                              :pattern
                                                                               ((ApplyTT @x21 @x22))
                                                                              :qid @query.79)))
                                                                           ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                           (and
                                                                            (implies
                                                                             ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                             (and
                                                                              ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                              (not
                                                                               ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                               (BoxBool_proj_0
                                                                                (PulseCore.Preorder.uu___is_Current
                                                                                 uu___1801
                                                                                 @x0
                                                                                 @x1
                                                                                 @x20)))
                                                                              ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                              (not
                                                                               ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                               (BoxBool_proj_0
                                                                                (PulseCore.Preorder.uu___is_Witnessed
                                                                                 uu___1801
                                                                                 @x0
                                                                                 @x1
                                                                                 @x20))))
                                                                             label_25)
                                                                            ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                            (forall ((@x22 Term))
                                                                             (! (implies
                                                                               (HasType
                                                                                @x22
                                                                                (PulseCore.Preorder.vhist
                                                                                 uu___1801
                                                                                 @x0
                                                                                 @x1))
                                                                               ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                               (forall ((@x23 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x23
                                                                                    PulseCore.FractionalPermission.perm)
                                                                                   ;; def=PulseCore.Preorder.fst(416,14-419,24); use=PulseCore.Preorder.fst(418,16-419,24)
                                                                                   (=
                                                                                    @x20
                                                                                    (PulseCore.Preorder.Current
                                                                                     uu___1801
                                                                                     @x0
                                                                                     @x1
                                                                                     @x22
                                                                                     @x23)))
                                                                                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                                  (forall
                                                                                    ((@x24 Term))
                                                                                   (! (implies
                                                                                     (HasType
                                                                                      @x24
                                                                                      Prims.unit)
                                                                                     ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                                     (Valid
                                                                                      ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                                      (ApplyTT
                                                                                       @x21
                                                                                       @x24)))
                                                                                    :qid @query.82)))
                                                                                 :qid @query.81)))
                                                                              :qid @query.80))
                                                                            (implies
                                                                             ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                             (not
                                                                              ;; def=PulseCore.Preorder.fst(416,14-416,19); use=PulseCore.Preorder.fst(418,16-418,21)
                                                                              (BoxBool_proj_0
                                                                               (PulseCore.Preorder.uu___is_Current
                                                                                uu___1801
                                                                                @x0
                                                                                @x1
                                                                                @x20)))
                                                                             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(403,7-423,52)
                                                                             (forall ((@x22 Term))
                                                                              (! (implies
                                                                                (and
                                                                                 (HasType
                                                                                  @x22
                                                                                  (PulseCore.Preorder.hist
                                                                                   uu___1801
                                                                                   @x0
                                                                                   @x1))
                                                                                 ;; def=PulseCore.Preorder.fst(416,14-420,24); use=PulseCore.Preorder.fst(418,16-420,24)
                                                                                 (=
                                                                                  @x20
                                                                                  (PulseCore.Preorder.Witnessed
                                                                                   uu___1801
                                                                                   @x0
                                                                                   @x1
                                                                                   @x22)))
                                                                                ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                (and
                                                                                 ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                 (or
                                                                                  label_26
                                                                                  ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                  (Valid
                                                                                   ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (PulseCore.Preorder.extends@tok
                                                                                        uu___1801)
                                                                                       @x0)
                                                                                      @x1)
                                                                                     @x12)
                                                                                    @x22)))
                                                                                 ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                 (forall
                                                                                   ((@x23 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x23
                                                                                      Prims.unit)
                                                                                     ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                     (Valid
                                                                                      ;; def=PulseCore.Preorder.fst(421,19-421,34); use=PulseCore.Preorder.fst(421,12-421,18)
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (ApplyTT
                                                                                         (ApplyTT
                                                                                          (PulseCore.Preorder.extends@tok
                                                                                           uu___1801)
                                                                                          @x0)
                                                                                         @x1)
                                                                                        @x12)
                                                                                       @x22)))
                                                                                    ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                    (and
                                                                                     ;; def=PulseCore.Preorder.fst(422,19-422,29); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                     (or
                                                                                      label_27
                                                                                      ;; def=PulseCore.Preorder.fst(422,19-422,29); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                      (= @x12 @x14))
                                                                                     ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                     (forall
                                                                                       ((@x24 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x24
                                                                                          Prims.unit)
                                                                                         ;; def=PulseCore.Preorder.fst(422,19-422,29); use=PulseCore.Preorder.fst(422,12-422,18)
                                                                                         (=
                                                                                          @x12
                                                                                          @x14))
                                                                                        ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                        (and
                                                                                         ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                         (or
                                                                                          label_28
                                                                                          ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                          (Valid
                                                                                           ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                           (FStar.PCM.composable
                                                                                            uu___1801
                                                                                            (PulseCore.Preorder.history
                                                                                             uu___1801
                                                                                             @x0
                                                                                             @x1)
                                                                                            @x8
                                                                                            @x3
                                                                                            (PulseCore.Preorder.Witnessed
                                                                                             uu___1801
                                                                                             @x0
                                                                                             @x1
                                                                                             @x14))))
                                                                                         ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                         (forall
                                                                                           ((@x25
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x25
                                                                                              Prims.unit)
                                                                                             ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                             (Valid
                                                                                              ;; def=PulseCore.Preorder.fst(423,19-423,52); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                              (FStar.PCM.composable
                                                                                               uu___1801
                                                                                               (PulseCore.Preorder.history
                                                                                                uu___1801
                                                                                                @x0
                                                                                                @x1)
                                                                                               @x8
                                                                                               @x3
                                                                                               (PulseCore.Preorder.Witnessed
                                                                                                uu___1801
                                                                                                @x0
                                                                                                @x1
                                                                                                @x14))))
                                                                                            ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                            (Valid
                                                                                             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(423,12-423,18)
                                                                                             (ApplyTT
                                                                                              @x21
                                                                                              @x25)))
                                                                                           :qid
                                                                                            @query.86))))
                                                                                       :qid
                                                                                        @query.85))))
                                                                                   :qid @query.84))))
                                                                               :qid @query.83)))))
                                                                          :qid @query.78)))
                                                                       :qid @query.77)))
                                                                    :qid @query.76)))
                                                                 :qid @query.75))))
                                                             :qid @query.71)))
                                                          :qid @query.70)))
                                                       :qid @query.69)))
                                                    :qid @query.68)))
                                                 :qid @query.67)))
                                              :qid @query.66)))))))))))))))))
                             :qid @query.13)))
                          :qid @query.12)))
                       :qid @query.11))))
                   :qid @query.8)))
                :qid @query.6))))
            :qid @query.4))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(396,3-425,6)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 (Tm_arrow_fb59b0c1861e206da407803efbf9eb7d uu___1801 @x0 @x1))
              ;; def=PulseCore.Preorder.fst(396,3-425,6); use=PulseCore.Preorder.fst(396,3-425,6)
              (forall ((@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
               (! (implies
                 (and
                  (HasType @x4 (PulseCore.Preorder.history uu___1801 @x0 @x1))
                  (HasType @x5 (PulseCore.Preorder.history uu___1801 @x0 @x1))
                  (HasType
                   @x6
                   (FStar.PCM.frame_preserving_upd
                    uu___1801
                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                    (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                    @x4
                    @x5))
                  (HasType @x7 (PulseCore.Preorder.history uu___1801 @x0 @x1))
                  ;; def=PulseCore.Preorder.fst(400,20-400,54); use=PulseCore.Preorder.fst(400,20-400,54)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(400,20-400,54); use=PulseCore.Preorder.fst(400,20-400,54)
                   (FStar.PCM.compatible
                    uu___1801
                    (PulseCore.Preorder.history uu___1801 @x0 @x1)
                    (PulseCore.Preorder.pcm_history uu___1801 @x0 @x1)
                    @x4
                    @x7)))
                 ;; def=PulseCore.Preorder.fst(401,19-401,55); use=PulseCore.Preorder.fst(401,19-401,55)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(401,19-401,55); use=PulseCore.Preorder.fst(401,19-401,55)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (PulseCore.Preorder.pcm_history_preorder@tok uu___1801) @x0)
                     @x1)
                    @x7)
                   (ApplyTT @x6 @x7))))
                :pattern (Tm_unit)
                :qid @query.88)))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(396,3-425,6)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 Prims.unit)
                ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(396,3-425,6)
                (Valid
                 ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(396,3-425,6)
                 (ApplyTT @x2 @x4)))
               :qid @query.89)))
            :qid @query.87))))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 20000000)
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

; QUERY ID: (PulseCore.Preorder.pcm_history_induces_preorder, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.curval (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.hval (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.hval_tot (Universe Term Term Term) Term)
(declare-fun Tm_refine_ce6edf3fab213b35b9142f983a89ff59 (Universe Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Equation for PulseCore.Preorder.curval
;;; Fact-ids: Name PulseCore.Preorder.curval; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(220,4-220,10); use=PulseCore.Preorder.fst(220,4-220,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (PulseCore.Preorder.curval @u0 @x1 @x2 @x3) (Prims.__proj__Cons__item__hd @u0 @x1 @x3))
    :pattern ((PulseCore.Preorder.curval @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Preorder.curval))
  :named equation_PulseCore.Preorder.curval))
; Equation for PulseCore.Preorder.hval
;;; Fact-ids: Name PulseCore.Preorder.hval; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(289,4-289,8); use=PulseCore.Preorder.fst(289,4-289,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.hval @u0 @x1 @x2 @x3)
     (FStar.Ghost.hide @u0 @x1 (PulseCore.Preorder.hval_tot @u0 @x1 @x2 @x3)))
    :pattern ((PulseCore.Preorder.hval @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Preorder.hval))
  :named equation_PulseCore.Preorder.hval))
; Equation for PulseCore.Preorder.hval_tot
;;; Fact-ids: Name PulseCore.Preorder.hval_tot; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(285,4-285,12); use=PulseCore.Preorder.fst(285,4-285,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.hval_tot @u0 @x1 @x2 @x3)
     (let ((@lb4 @x3))
      (ite
       (is-PulseCore.Preorder.Current @lb4)
       (PulseCore.Preorder.curval @u0 @x1 @x2 (PulseCore.Preorder.Current_@h @lb4))
       Tm_unit)))
    :pattern ((PulseCore.Preorder.hval_tot @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Preorder.hval_tot))
  :named equation_PulseCore.Preorder.hval_tot))
; haseq for Tm_refine_ce6edf3fab213b35b9142f983a89ff59
;;; Fact-ids: Name PulseCore.Preorder.__proj__Current__item__h; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2))))
    :qid haseqTm_refine_ce6edf3fab213b35b9142f983a89ff59))
  :named haseqTm_refine_ce6edf3fab213b35b9142f983a89ff59))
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
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Preorder.__proj__Current__item__h; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
      (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current @u2 @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ce6edf3fab213b35b9142f983a89ff59))
  :named refinement_interpretation_Tm_refine_ce6edf3fab213b35b9142f983a89ff59))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.__proj__Current__item__h; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(283,4-283,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ce6edf3fab213b35b9142f983a89ff59))
  :named refinement_kinding_Tm_refine_ce6edf3fab213b35b9142f983a89ff59))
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
;;; Fact-ids: Name PulseCore.Preorder.curval; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(220,4-220,10); use=PulseCore.Preorder.fst(220,4-220,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.vhist @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.curval @u0 @x1 @x2 @x3) @x1))
    :pattern ((PulseCore.Preorder.curval @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.curval))
  :named typing_PulseCore.Preorder.curval))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.hval; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(289,4-289,8); use=PulseCore.Preorder.fst(289,4-289,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.hval @u0 @x1 @x2 @x3) (FStar.Ghost.erased @u0 @x1)))
    :pattern ((PulseCore.Preorder.hval @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.hval))
  :named typing_PulseCore.Preorder.hval))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.hval_tot; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(285,4-285,12); use=PulseCore.Preorder.fst(285,4-285,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.hval_tot @u0 @x1 @x2 @x3) @x1))
    :pattern ((PulseCore.Preorder.hval_tot @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.hval_tot))
  :named typing_PulseCore.Preorder.hval_tot))
(push) ;; push{1
; universe local constant
(declare-fun uu___126 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_79105a9cecaf378ed060e77167b8a02b (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(429,25-429,45); use=PulseCore.Preorder.fst(429,25-429,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
  :named refinement_kinding_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(429,25-429,45); use=PulseCore.Preorder.fst(429,25-429,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=PulseCore.Preorder.fst(429,30-429,43); use=PulseCore.Preorder.fst(429,30-429,43)
      (Valid
       ;; def=PulseCore.Preorder.fst(429,30-429,43); use=PulseCore.Preorder.fst(429,30-429,43)
       (ApplyTT
        (ApplyTT @x3 (FStar.Ghost.reveal @u2 @x4 (PulseCore.Preorder.hval @u2 @x4 @x3 @x5)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
  :named refinement_interpretation_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
; haseq for Tm_refine_79105a9cecaf378ed060e77167b8a02b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(429,25-429,45); use=PulseCore.Preorder.fst(429,25-429,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_79105a9cecaf378ed060e77167b8a02b))
  :named haseqTm_refine_79105a9cecaf378ed060e77167b8a02b))

; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (h0: PulseCore.Preorder.history a p {Current? h0})
;   (v: a{p (PulseCore.Preorder.hval h0) v}).
;   (* - Could not prove post-condition *)
;   forall (b: h0: PulseCore.Preorder.history a p {Current? h0}).
;     h0 == b ==>
;     (~(Current? b) ==> Prims.l_False) /\
;     (forall (b: PulseCore.Preorder.vhist p) (b: PulseCore.FractionalPermission.perm).
;         b == PulseCore.Preorder.Current b b ==>
;         PulseCore.Preorder.qhistory p (v :: b) /\ Cons? (v :: b))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extend_history'’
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
       (HasType @x0 (Tm_type uu___126))
       (HasType @x1 (FStar.Preorder.preorder uu___126 @x0))
       (HasType @x2 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 uu___126 @x0 @x1))
       (HasType @x3 (Tm_refine_79105a9cecaf378ed060e77167b8a02b uu___126 @x1 @x0 @x2)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(431,2-432,21)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 uu___126 @x0 @x1))
          ;; def=PulseCore.Preorder.fst(428,27-431,18); use=PulseCore.Preorder.fst(431,7-431,23)
          (= @x2 @x4))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(431,2-432,21)
         (and
          (implies
           ;; def=PulseCore.Preorder.fst(431,7-431,18); use=PulseCore.Preorder.fst(431,7-431,18)
           (not
            ;; def=PulseCore.Preorder.fst(431,7-431,18); use=PulseCore.Preorder.fst(431,7-431,18)
            (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___126 @x0 @x1 @x4)))
           label_1)
          ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(431,2-432,21)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (PulseCore.Preorder.vhist uu___126 @x0 @x1))
             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(431,2-432,21)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 PulseCore.FractionalPermission.perm)
                 ;; def=PulseCore.Preorder.fst(431,7-431,18); use=PulseCore.Preorder.fst(431,7-431,18)
                 (= @x4 (PulseCore.Preorder.Current uu___126 @x0 @x1 @x5 @x6)))
                ;; def=PulseCore.Preorder.fst(94,50-217,58); use=PulseCore.Preorder.fst(432,11-432,19)
                (and
                 ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(432,11-432,19)
                 (or
                  label_2
                  ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(432,11-432,19)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(432,11-432,19)
                   (PulseCore.Preorder.qhistory uu___126 @x0 @x1 (Prims.Cons uu___126 @x0 @x3 @x5))))
                 ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(432,11-432,19)
                 (or
                  label_3
                  ;; def=PulseCore.Preorder.fst(217,51-217,58); use=PulseCore.Preorder.fst(432,11-432,19)
                  (BoxBool_proj_0
                   (Prims.uu___is_Cons uu___126 @x0 (Prims.Cons uu___126 @x0 @x3 @x5))))))
               :qid @query.3)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Preorder.extend_history', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.frame_preserving (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.extend_history_ (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.hperm (Universe Term Term Term) Term)
(declare-fun Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 (Term Universe Term Term Term) Term)
(declare-fun Tm_refine_79105a9cecaf378ed060e77167b8a02b (Universe Term Term Term) Term)
; Equation for FStar.PCM.frame_preserving
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(171,4-171,20); use=FStar.PCM.fst(171,4-171,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.frame_preserving @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and
      (Prims.l_Forall @u0 @x1 (Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 @x1 @u0 @x2 @x3 @x4))
      (Prims.l_Forall @u0 @x1 (Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 @x1 @u0 @x2 @x3 @x4))))
    :pattern ((FStar.PCM.frame_preserving @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_FStar.PCM.frame_preserving))
  :named defn_equation_FStar.PCM.frame_preserving))
; Equation for FStar.PCM.frame_preserving
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(171,4-171,20); use=FStar.PCM.fst(171,4-171,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (FStar.PCM.frame_preserving @u0 @x1 @x2 @x3 @x4))
     ;; def=FStar.PCM.fst(172,4-173,101); use=FStar.PCM.fst(172,4-173,101)
     (and
      ;; def=FStar.PCM.fst(172,4-172,69); use=FStar.PCM.fst(172,4-172,69)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          ;; def=FStar.PCM.fst(172,19-172,41); use=FStar.PCM.fst(172,19-172,41)
          (Valid
           ;; def=FStar.PCM.fst(172,19-172,41); use=FStar.PCM.fst(172,19-172,41)
           (FStar.PCM.composable @u0 @x1 @x2 @x5 @x3)))
         ;; def=FStar.PCM.fst(172,46-172,68); use=FStar.PCM.fst(172,46-172,68)
         (Valid
          ;; def=FStar.PCM.fst(172,46-172,68); use=FStar.PCM.fst(172,46-172,68)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x4)))
        :qid equation_FStar.PCM.frame_preserving.1))
      ;; def=FStar.PCM.fst(173,4-173,101); use=FStar.PCM.fst(173,4-173,101)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x1)
          ;; def=FStar.PCM.fst(173,54-173,76); use=FStar.PCM.fst(173,54-173,76)
          (Valid
           ;; def=FStar.PCM.fst(173,54-173,76); use=FStar.PCM.fst(173,54-173,76)
           (FStar.PCM.composable @u0 @x1 @x2 @x5 @x3)))
         ;; def=FStar.PCM.fst(173,81-173,100); use=FStar.PCM.fst(173,81-173,100)
         (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x4) @x4))
        :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x5 @x3))
        :qid equation_FStar.PCM.frame_preserving.2))))
    :pattern ((FStar.PCM.frame_preserving @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.frame_preserving))
  :named equation_FStar.PCM.frame_preserving))
; Equation for PulseCore.Preorder.extend_history'
;;; Fact-ids: Name PulseCore.Preorder.extend_history'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(428,4-428,19); use=PulseCore.Preorder.fst(428,4-428,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.extend_history_ @u0 @x1 @x2 @x3 @x4)
     (let ((@lb5 @x3))
      (ite
       (is-PulseCore.Preorder.Current @lb5)
       (PulseCore.Preorder.Current
        @u0
        @x1
        @x2
        (Prims.Cons @u0 @x1 @x4 (PulseCore.Preorder.Current_@h @lb5))
        (PulseCore.Preorder.Current_@f @lb5))
       Tm_unit)))
    :pattern ((PulseCore.Preorder.extend_history_ @u0 @x1 @x2 @x3 @x4))
    :qid equation_PulseCore.Preorder.extend_history_))
  :named equation_PulseCore.Preorder.extend_history_))
; Equation for PulseCore.Preorder.hperm
;;; Fact-ids: Name PulseCore.Preorder.hperm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(292,4-292,9); use=PulseCore.Preorder.fst(292,4-292,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.hperm @u0 @x1 @x2 @x3)
     (let ((@lb4 @x3))
      (ite (is-PulseCore.Preorder.Current @lb4) (PulseCore.Preorder.Current_@f @lb4) Tm_unit)))
    :pattern ((PulseCore.Preorder.hperm @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Preorder.hperm))
  :named equation_PulseCore.Preorder.hperm))
; haseq for Tm_refine_79105a9cecaf378ed060e77167b8a02b
;;; Fact-ids: Name PulseCore.Preorder.extend_history'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(429,25-429,45); use=PulseCore.Preorder.fst(429,25-429,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_79105a9cecaf378ed060e77167b8a02b))
  :named haseqTm_refine_79105a9cecaf378ed060e77167b8a02b))
; interpretation_Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(172,4-172,69); use=FStar.PCM.fst(172,4-172,69)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (FStar.PCM.composable @u2 @x1 @x3 @x0 @x4)
      (FStar.PCM.composable @u2 @x1 @x3 @x0 @x5)))
    :pattern ((ApplyTT (Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0))
  :named interpretation_Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0))
; interpretation_Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(173,4-173,101); use=FStar.PCM.fst(173,4-173,101)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (FStar.PCM.composable @u2 @x1 @x3 @x0 @x4)
      (Prims.eq2 @u2 @x1 (FStar.PCM.op @u2 @x1 @x3 @x0 @x5) @x5)))
    :pattern ((ApplyTT (Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341))
  :named interpretation_Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(172,4-172,69); use=FStar.PCM.fst(172,4-172,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(172,4-172,69); use=FStar.PCM.fst(172,4-172,69)
     (forall ((@x5 Term))
      (! (implies
        (and
         (HasType @x5 @x1)
         ;; def=FStar.PCM.fst(172,19-172,41); use=FStar.PCM.fst(172,19-172,41)
         (Valid
          ;; def=FStar.PCM.fst(172,19-172,41); use=FStar.PCM.fst(172,19-172,41)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x3)))
        ;; def=FStar.PCM.fst(172,46-172,68); use=FStar.PCM.fst(172,46-172,68)
        (Valid
         ;; def=FStar.PCM.fst(172,46-172,68); use=FStar.PCM.fst(172,46-172,68)
         (FStar.PCM.composable @u0 @x1 @x2 @x5 @x4)))
       :qid l_quant_interp_00519edf24a22da53380017420920a3a.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_00519edf24a22da53380017420920a3a))
  :named l_quant_interp_00519edf24a22da53380017420920a3a))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(173,4-173,101); use=FStar.PCM.fst(173,4-173,101)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 @x1 @u0 @x2 @x3 @x4)))
     ;; def=FStar.PCM.fst(173,4-173,101); use=FStar.PCM.fst(173,4-173,101)
     (forall ((@x5 Term))
      (! (implies
        (and
         (HasType @x5 @x1)
         ;; def=FStar.PCM.fst(173,54-173,76); use=FStar.PCM.fst(173,54-173,76)
         (Valid
          ;; def=FStar.PCM.fst(173,54-173,76); use=FStar.PCM.fst(173,54-173,76)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x3)))
        ;; def=FStar.PCM.fst(173,81-173,100); use=FStar.PCM.fst(173,81-173,100)
        (= (FStar.PCM.op @u0 @x1 @x2 @x5 @x4) @x4))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 @x5 @x3))
       :qid l_quant_interp_2ba0d09b9edb7363c09abb70f5e26cee.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 @x1 @u0 @x2 @x3 @x4))))
    :qid l_quant_interp_2ba0d09b9edb7363c09abb70f5e26cee))
  :named l_quant_interp_2ba0d09b9edb7363c09abb70f5e26cee))
; refinement_interpretation
;;; Fact-ids: Name PulseCore.Preorder.extend_history'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(429,25-429,45); use=PulseCore.Preorder.fst(429,25-429,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=PulseCore.Preorder.fst(429,30-429,43); use=PulseCore.Preorder.fst(429,30-429,43)
      (Valid
       ;; def=PulseCore.Preorder.fst(429,30-429,43); use=PulseCore.Preorder.fst(429,30-429,43)
       (ApplyTT
        (ApplyTT @x3 (FStar.Ghost.reveal @u2 @x4 (PulseCore.Preorder.hval @u2 @x4 @x3 @x5)))
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
  :named refinement_interpretation_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.extend_history'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(429,25-429,45); use=PulseCore.Preorder.fst(429,25-429,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
  :named refinement_kinding_Tm_refine_79105a9cecaf378ed060e77167b8a02b))
; free var typing
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(171,4-171,20); use=FStar.PCM.fst(171,4-171,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.PCM.frame_preserving @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.PCM.frame_preserving @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.frame_preserving))
  :named typing_FStar.PCM.frame_preserving))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.extend_history'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(428,4-428,19); use=PulseCore.Preorder.fst(428,4-428,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_79105a9cecaf378ed060e77167b8a02b @u0 @x2 @x1 @x3)))
     (HasType
      (PulseCore.Preorder.extend_history_ @u0 @x1 @x2 @x3 @x4)
      (PulseCore.Preorder.history @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.extend_history_ @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Preorder.extend_history_))
  :named typing_PulseCore.Preorder.extend_history_))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.hperm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(292,4-292,9); use=PulseCore.Preorder.fst(292,4-292,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.hperm @u0 @x1 @x2 @x3) PulseCore.FractionalPermission.perm))
    :pattern ((PulseCore.Preorder.hperm @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.hperm))
  :named typing_PulseCore.Preorder.hperm))
; typing_Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(172,4-172,69); use=FStar.PCM.fst(172,4-172,69)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0))
  :named typing_Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0))
; typing_Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341
;;; Fact-ids: Name FStar.PCM.frame_preserving; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(173,4-173,101); use=FStar.PCM.fst(173,4-173,101)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341))
  :named typing_Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341))
(push) ;; push{1
; universe local constant
(declare-fun uu___116 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_66fc60b054e1282e60cb9e15bc551182 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(435,39-435,88); use=PulseCore.Preorder.fst(435,39-435,88)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
  :named refinement_kinding_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(435,39-435,88); use=PulseCore.Preorder.fst(435,39-435,88)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(435,55-435,66); use=PulseCore.Preorder.fst(435,55-435,66)
      (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current @u2 @x3 @x4 @x1))
      ;; def=PulseCore.Preorder.fst(435,70-435,86); use=PulseCore.Preorder.fst(435,70-435,86)
      (= (PulseCore.Preorder.hperm @u2 @x3 @x4 @x1) (BoxReal 1.0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
  :named refinement_interpretation_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
; haseq for Tm_refine_66fc60b054e1282e60cb9e15bc551182
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(435,39-435,88); use=PulseCore.Preorder.fst(435,39-435,88)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2))))
    :qid haseqTm_refine_66fc60b054e1282e60cb9e15bc551182))
  :named haseqTm_refine_66fc60b054e1282e60cb9e15bc551182))

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(437,4-437,66); use=PulseCore.Preorder.fst(438,4-438,6)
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
; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (h0: PulseCore.Preorder.history a p {Current? h0 /\ PulseCore.Preorder.hperm h0 == 1.0R})
;   (v: a{p (PulseCore.Preorder.hval h0) v}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       Current? h0 /\ PulseCore.Preorder.hperm h0 == 1.0R ==> Current? h0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.PCM.frame_preserving PulseCore.Preorder.pcm_history
;             h0
;             (PulseCore.Preorder.extend_history' h0 v) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extend_history'_is_frame_preserving’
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
       (HasType @x0 (Tm_type uu___116))
       (HasType @x1 (FStar.Preorder.preorder uu___116 @x0))
       (HasType @x2 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 uu___116 @x0 @x1))
       (HasType @x3 (Tm_refine_79105a9cecaf378ed060e77167b8a02b uu___116 @x1 @x0 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=PulseCore.Preorder.fst(438,4-438,6); use=PulseCore.Preorder.fst(438,4-438,6)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
           ;; def=PulseCore.Preorder.fst(435,55-435,66); use=PulseCore.Preorder.fst(438,4-438,6)
           (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___116 @x0 @x1 @x2))
           ;; def=PulseCore.Preorder.fst(435,70-435,86); use=PulseCore.Preorder.fst(438,4-438,6)
           (= (PulseCore.Preorder.hperm uu___116 @x0 @x1 @x2) (BoxReal 1.0)))
          ;; def=PulseCore.Preorder.fst(428,42-428,53); use=PulseCore.Preorder.fst(437,60-437,62)
          (or
           label_1
           ;; def=PulseCore.Preorder.fst(428,42-428,53); use=PulseCore.Preorder.fst(438,4-438,6)
           (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___116 @x0 @x1 @x2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(438,4-438,6)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=PulseCore.Preorder.fst(437,10-437,66); use=PulseCore.Preorder.fst(438,4-438,6)
               (or
                label_3
                ;; def=PulseCore.Preorder.fst(437,10-437,66); use=PulseCore.Preorder.fst(438,4-438,6)
                (Valid
                 ;; def=PulseCore.Preorder.fst(437,10-437,66); use=PulseCore.Preorder.fst(438,4-438,6)
                 (FStar.PCM.frame_preserving
                  uu___116
                  (PulseCore.Preorder.history uu___116 @x0 @x1)
                  (PulseCore.Preorder.pcm_history uu___116 @x0 @x1)
                  @x2
                  (PulseCore.Preorder.extend_history_ uu___116 @x0 @x1 @x2 @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(438,4-438,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(438,4-438,6)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(438,4-438,6)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(438,4-438,6)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x4 @x5)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Preorder.extend_history'_is_frame_preserving, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___116 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_66fc60b054e1282e60cb9e15bc551182 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(435,39-435,88); use=PulseCore.Preorder.fst(435,39-435,88)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
  :named refinement_kinding_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(435,39-435,88); use=PulseCore.Preorder.fst(435,39-435,88)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(435,55-435,66); use=PulseCore.Preorder.fst(435,55-435,66)
      (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current @u2 @x3 @x4 @x1))
      ;; def=PulseCore.Preorder.fst(435,70-435,86); use=PulseCore.Preorder.fst(435,70-435,86)
      (= (PulseCore.Preorder.hperm @u2 @x3 @x4 @x1) (BoxReal 1.0))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
  :named refinement_interpretation_Tm_refine_66fc60b054e1282e60cb9e15bc551182))
; haseq for Tm_refine_66fc60b054e1282e60cb9e15bc551182
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(435,39-435,88); use=PulseCore.Preorder.fst(435,39-435,88)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 @u0 @x1 @x2))))
    :qid haseqTm_refine_66fc60b054e1282e60cb9e15bc551182))
  :named haseqTm_refine_66fc60b054e1282e60cb9e15bc551182))
; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (h0: PulseCore.Preorder.history a p {Current? h0 /\ PulseCore.Preorder.hperm h0 == 1.0R}).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v: a).
;     (* - Subtyping check failed\n  - Expected type h: history a p {Current? h}\n    got type h0: history a p {Current? h0 /\ hperm h0 == 1.0R} *)
;     Current? h0 /\ PulseCore.Preorder.hperm h0 == 1.0R ==> Current? h0
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let extend_history'_is_frame_preserving’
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
       (HasType @x0 (Tm_type uu___116))
       (HasType @x1 (FStar.Preorder.preorder uu___116 @x0))
       (HasType @x2 (Tm_refine_66fc60b054e1282e60cb9e15bc551182 uu___116 @x0 @x1)))
      ;; def=PulseCore.Preorder.fst(438,4-438,6); use=PulseCore.Preorder.fst(438,4-438,6)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 @x0)
          ;; def=PulseCore.Preorder.fst(435,55-435,66); use=PulseCore.Preorder.fst(438,4-438,6)
          (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___116 @x0 @x1 @x2))
          ;; def=PulseCore.Preorder.fst(435,70-435,86); use=PulseCore.Preorder.fst(438,4-438,6)
          (= (PulseCore.Preorder.hperm uu___116 @x0 @x1 @x2) (BoxReal 1.0)))
         ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(436,52-436,54)
         (or
          label_1
          ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(438,4-438,6)
          (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___116 @x0 @x1 @x2))))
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

; QUERY ID: (PulseCore.Preorder.extend_history'_is_frame_preserving, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___78 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (h: PulseCore.Preorder.history a p)
;   (v: FStar.Ghost.erased a)
;   (f: PulseCore.FractionalPermission.perm).
;   (* - Could not prove post-condition *) Current? h /\ PulseCore.Preorder.hval h == v ==> Current? h
; Context: While encoding a query
; While typechecking the top-level declaration ‘let history_val’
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
       (HasType @x0 (Tm_type uu___78))
       (HasType @x1 (FStar.Preorder.preorder uu___78 @x0))
       (HasType @x2 (PulseCore.Preorder.history uu___78 @x0 @x1))
       (HasType @x3 (FStar.Ghost.erased uu___78 @x0))
       (HasType @x4 PulseCore.FractionalPermission.perm)
       ;; def=PulseCore.Preorder.fst(442,4-442,14); use=PulseCore.Preorder.fst(442,4-442,14)
       (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___78 @x0 @x1 @x2))
       ;; def=PulseCore.Preorder.fst(442,18-442,29); use=PulseCore.Preorder.fst(442,18-442,29)
       (= (PulseCore.Preorder.hval uu___78 @x0 @x1 @x2) @x3))
      ;; def=PulseCore.Preorder.fst(292,31-292,41); use=PulseCore.Preorder.fst(442,39-442,40)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(292,31-292,41); use=PulseCore.Preorder.fst(442,39-442,40)
       (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___78 @x0 @x1 @x2))))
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

; QUERY ID: (PulseCore.Preorder.history_val, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Real.op_Slash_Dot (Term Term) Term)
(declare-fun PulseCore.Preorder.__proj__Current__item__f (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.__proj__Current__item__h (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.history_val (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_9e0f88e4acb351412af94f4da769e2c3 () Term)
; Equation for PulseCore.Preorder.history_val
;;; Fact-ids: Name PulseCore.Preorder.history_val; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(440,4-440,15); use=PulseCore.Preorder.fst(440,4-440,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (PulseCore.Preorder.history_val @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.b2t (PulseCore.Preorder.uu___is_Current @u0 @x1 @x2 @x3))
        (Prims.eq2 @u0 (FStar.Ghost.erased @u0 @x1) (PulseCore.Preorder.hval @u0 @x1 @x2 @x3) @x4))
       (Prims.eq2
        U_zero
        PulseCore.FractionalPermission.perm
        (PulseCore.Preorder.hperm @u0 @x1 @x2 @x3)
        @x5))
      (FStar.Real.op_Less_Equals_Dot @x5 (FStar.Real.one Dummy_value))))
    :pattern ((PulseCore.Preorder.history_val @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_PulseCore.Preorder.history_val))
  :named defn_equation_PulseCore.Preorder.history_val))
; Equation for PulseCore.Preorder.history_val
;;; Fact-ids: Name PulseCore.Preorder.history_val; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(440,4-440,15); use=PulseCore.Preorder.fst(440,4-440,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (PulseCore.Preorder.history_val @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=PulseCore.Preorder.fst(442,4-442,58); use=PulseCore.Preorder.fst(442,4-442,58)
     (and
      ;; def=PulseCore.Preorder.fst(442,4-442,14); use=PulseCore.Preorder.fst(442,4-442,14)
      (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current @u0 @x1 @x2 @x3))
      ;; def=PulseCore.Preorder.fst(442,18-442,29); use=PulseCore.Preorder.fst(442,18-442,29)
      (= (PulseCore.Preorder.hval @u0 @x1 @x2 @x3) @x4)
      ;; def=PulseCore.Preorder.fst(442,33-442,45); use=PulseCore.Preorder.fst(442,33-442,45)
      (= (PulseCore.Preorder.hperm @u0 @x1 @x2 @x3) @x5)
      ;; def=PulseCore.Preorder.fst(442,49-442,58); use=PulseCore.Preorder.fst(442,49-442,58)
      (Valid
       ;; def=PulseCore.Preorder.fst(442,49-442,58); use=PulseCore.Preorder.fst(442,49-442,58)
       (FStar.Real.op_Less_Equals_Dot @x5 (FStar.Real.one Dummy_value)))))
    :pattern ((PulseCore.Preorder.history_val @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_PulseCore.Preorder.history_val))
  :named equation_PulseCore.Preorder.history_val))
; haseq for Tm_refine_9e0f88e4acb351412af94f4da769e2c3
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
   (Valid (Prims.hasEq U_zero FStar.Real.real)))
  :named haseqTm_refine_9e0f88e4acb351412af94f4da769e2c3))
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxReal_proj_0 @x1) 0))
     (= (FStar.Real.op_Slash_Dot @x0 @x1) (BoxReal (/ (BoxReal_proj_0 @x0) (BoxReal_proj_0 @x1)))))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid primitive_FStar.Real.op_Slash_Dot))
  :named primitive_FStar.Real.op_Slash_Dot))
; Projector equation
;;; Fact-ids: Name PulseCore.Preorder.__proj__Current__item__f; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,27-283,28); use=PulseCore.Preorder.fst(283,27-283,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.__proj__Current__item__f @u0 @x1 @x2 @x3)
     (PulseCore.Preorder.Current_@f @x3))
    :pattern ((PulseCore.Preorder.__proj__Current__item__f @u0 @x1 @x2 @x3))
    :qid proj_equation_PulseCore.Preorder.Current_@f))
  :named proj_equation_PulseCore.Preorder.Current_@f))
; Projector equation
;;; Fact-ids: Name PulseCore.Preorder.__proj__Current__item__h; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,14-283,15); use=PulseCore.Preorder.fst(283,14-283,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.__proj__Current__item__h @u0 @x1 @x2 @x3)
     (PulseCore.Preorder.Current_@h @x3))
    :pattern ((PulseCore.Preorder.__proj__Current__item__h @u0 @x1 @x2 @x3))
    :qid proj_equation_PulseCore.Preorder.Current_@h))
  :named proj_equation_PulseCore.Preorder.Current_@h))
; refinement_interpretation
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,21-39,39); use=FStar.Real.fsti(39,21-39,39)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3)
     (and
      (HasTypeFuel @u0 @x1 FStar.Real.real)
      ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
      (not
       ;; def=FStar.Real.fsti(39,28-39,38); use=FStar.Real.fsti(39,28-39,38)
       (= @x1 (BoxReal 0.0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
    :qid refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
  :named refinement_interpretation_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; refinement kinding
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! (HasType Tm_refine_9e0f88e4acb351412af94f4da769e2c3 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
; free var typing
;;; Fact-ids: Name FStar.Real.op_Slash_Dot; Namespace FStar.Real
(assert
 (! ;; def=FStar.Real.fsti(39,6-39,8); use=FStar.Real.fsti(39,6-39,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Real.real) (HasType @x1 Tm_refine_9e0f88e4acb351412af94f4da769e2c3))
     (HasType (FStar.Real.op_Slash_Dot @x0 @x1) FStar.Real.real))
    :pattern ((FStar.Real.op_Slash_Dot @x0 @x1))
    :qid typing_FStar.Real.op_Slash_Dot))
  :named typing_FStar.Real.op_Slash_Dot))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.__proj__Current__item__f; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,27-283,28); use=PulseCore.Preorder.fst(283,27-283,28)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2)))
     (HasType
      (PulseCore.Preorder.__proj__Current__item__f @u0 @x1 @x2 @x3)
      PulseCore.FractionalPermission.perm))
    :pattern ((PulseCore.Preorder.__proj__Current__item__f @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.__proj__Current__item__f))
  :named typing_PulseCore.Preorder.__proj__Current__item__f))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.__proj__Current__item__h; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(283,14-283,15); use=PulseCore.Preorder.fst(283,14-283,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Tm_refine_ce6edf3fab213b35b9142f983a89ff59 @u0 @x1 @x2)))
     (HasType
      (PulseCore.Preorder.__proj__Current__item__h @u0 @x1 @x2 @x3)
      (PulseCore.Preorder.vhist @u0 @x1 @x2)))
    :pattern ((PulseCore.Preorder.__proj__Current__item__h @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.__proj__Current__item__h))
  :named typing_PulseCore.Preorder.__proj__Current__item__h))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.history_val; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(440,4-440,15); use=PulseCore.Preorder.fst(440,4-440,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.history @u0 @x1 @x2))
      (HasType @x4 (FStar.Ghost.erased @u0 @x1))
      (HasType @x5 PulseCore.FractionalPermission.perm))
     (HasType (PulseCore.Preorder.history_val @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((PulseCore.Preorder.history_val @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_PulseCore.Preorder.history_val))
  :named typing_PulseCore.Preorder.history_val))
(push) ;; push{1
; universe local constant
(declare-fun uu___253 () Universe)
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
(declare-fun Tm_refine_df207aa92b8447e04ea6d8e92e22155e (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(444,24-444,81); use=PulseCore.Preorder.fst(444,24-444,81)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_df207aa92b8447e04ea6d8e92e22155e @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_df207aa92b8447e04ea6d8e92e22155e @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_df207aa92b8447e04ea6d8e92e22155e))
  :named refinement_kinding_Tm_refine_df207aa92b8447e04ea6d8e92e22155e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(444,24-444,81); use=PulseCore.Preorder.fst(444,24-444,81)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.history @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(444,41-444,51); use=PulseCore.Preorder.fst(444,41-444,51)
      (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current @u2 @x3 @x4 @x1))
      ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(444,55-444,77)
      (Valid
       ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(444,55-444,77)
       (FStar.Real.op_Less_Equals_Dot
        (PulseCore.Preorder.__proj__Current__item__f @u2 @x3 @x4 @x1)
        (FStar.Real.one Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_df207aa92b8447e04ea6d8e92e22155e))
  :named refinement_interpretation_Tm_refine_df207aa92b8447e04ea6d8e92e22155e))
; haseq for Tm_refine_df207aa92b8447e04ea6d8e92e22155e
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(444,24-444,81); use=PulseCore.Preorder.fst(444,24-444,81)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e @u0 @x1 @x2))))
    :qid haseqTm_refine_df207aa92b8447e04ea6d8e92e22155e))
  :named haseqTm_refine_df207aa92b8447e04ea6d8e92e22155e))



; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (h: PulseCore.Preorder.history a p {Current? h /\ h.f <=. FStar.Real.one}).
;   (forall (half: PulseCore.Preorder.history a p).
;       (Current? h /\ FStar.PCM.composable PulseCore.Preorder.pcm_history half half ==>
;         FStar.PCM.composable PulseCore.Preorder.pcm_history half half) /\
;       (Current? h /\ FStar.PCM.composable PulseCore.Preorder.pcm_history half half /\
;         FStar.PCM.op PulseCore.Preorder.pcm_history half half == h ==>
;         Current? half /\
;         (forall (any_result: PulseCore.Preorder.history a p).
;             half == any_result ==>
;             (forall (any_result: PulseCore.Preorder.vhist p).
;                 half.h == any_result ==> Current? h /\ h.f <=. FStar.Real.one ==> Current? h))) /\
;       (Current? h /\ FStar.PCM.composable PulseCore.Preorder.pcm_history half half /\
;         FStar.PCM.op PulseCore.Preorder.pcm_history half half == h /\ half.h == h.h ==>
;         (Current? h /\ h.f <=. FStar.Real.one ==> Current? h) /\
;         (forall (any_result:
;             h: PulseCore.Preorder.history a p {Current? h /\ h.f <=. FStar.Real.one}).
;             h == any_result ==>
;             (forall (any_result: FStar.Ghost.erased a).
;                 PulseCore.Preorder.hval h == any_result ==> Current? half)))) /\
;   (forall (b: h: PulseCore.Preorder.history a p {Current? h /\ h.f <=. FStar.Real.one}).
;       h == b ==>
;       (forall (half: PulseCore.Preorder.history a p).
;           (Current? h /\ FStar.PCM.composable PulseCore.Preorder.pcm_history half half ==>
;             FStar.PCM.composable PulseCore.Preorder.pcm_history half half) /\
;           (Current? h /\ FStar.PCM.composable PulseCore.Preorder.pcm_history half half /\
;             FStar.PCM.op PulseCore.Preorder.pcm_history half half == h ==>
;             Current? half /\
;             (forall (any_result: PulseCore.Preorder.history a p).
;                 half == any_result ==>
;                 (forall (any_result: PulseCore.Preorder.vhist p).
;                     half.h == any_result ==> Current? h /\ h.f <=. FStar.Real.one ==> Current? h))) /\
;           (Current? h /\ FStar.PCM.composable PulseCore.Preorder.pcm_history half half /\
;             FStar.PCM.op PulseCore.Preorder.pcm_history half half == h /\ half.h == h.h ==>
;             (Current? h /\ h.f <=. FStar.Real.one ==> Current? h) /\
;             (forall (any_result:
;                 h: PulseCore.Preorder.history a p {Current? h /\ h.f <=. FStar.Real.one}).
;                 h == any_result ==>
;                 (forall (any_result: FStar.Ghost.erased a).
;                     PulseCore.Preorder.hval h == any_result ==> Current? half)))) /\
;       (~(Current? b) ==> Prims.l_False) /\
;       (forall (b: PulseCore.Preorder.vhist p) (b: PulseCore.FractionalPermission.perm).
;           b == PulseCore.Preorder.Current b b ==>
;           b /. 2.0R >. 0.0R /\
;           (forall (return_val: PulseCore.FractionalPermission.perm).
;               return_val == b /. 2.0R ==>
;               (forall (any_result: PulseCore.Preorder.history a p).
;                   PulseCore.Preorder.Current b (b /. 2.0R) == any_result ==>
;                   Current? h /\
;                   FStar.PCM.composable PulseCore.Preorder.pcm_history
;                     (PulseCore.Preorder.Current b (b /. 2.0R))
;                     (PulseCore.Preorder.Current b (b /. 2.0R)) /\
;                   FStar.PCM.op PulseCore.Preorder.pcm_history
;                     (PulseCore.Preorder.Current b (b /. 2.0R))
;                     (PulseCore.Preorder.Current b (b /. 2.0R)) ==
;                   h /\ (PulseCore.Preorder.Current b (b /. 2.0R)).h == h.h /\
;                   PulseCore.Preorder.history_val (PulseCore.Preorder.Current b (b /. 2.0R))
;                     (PulseCore.Preorder.hval h)
;                     (PulseCore.Preorder.Current b (b /. 2.0R)).f))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let split_current’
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
       (HasType @x0 (Tm_type uu___253))
       (HasType @x1 (FStar.Preorder.preorder uu___253 @x0))
       (HasType @x2 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e uu___253 @x0 @x1)))
      ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(445,4-453,25)
      (and
       ;; def=PulseCore.Preorder.fst(452,3-453,25); use=PulseCore.Preorder.fst(452,3-453,25)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (PulseCore.Preorder.history uu___253 @x0 @x1))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
          (and
           (implies
            ;; def=PulseCore.Preorder.fst(446,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
            (and
             ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(452,3-453,25)
             (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
             ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
             (Valid
              ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
              (FStar.PCM.composable
               uu___253
               (PulseCore.Preorder.history uu___253 @x0 @x1)
               (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
               @x3
               @x3)))
            ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(448,24-448,28)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(452,3-453,25)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(452,3-453,25)
              (FStar.PCM.composable
               uu___253
               (PulseCore.Preorder.history uu___253 @x0 @x1)
               (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
               @x3
               @x3))))
           (implies
            ;; def=PulseCore.Preorder.fst(446,4-448,34); use=PulseCore.Preorder.fst(452,3-453,25)
            (and
             ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(452,3-453,25)
             (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
             ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
             (Valid
              ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
              (FStar.PCM.composable
               uu___253
               (PulseCore.Preorder.history uu___253 @x0 @x1)
               (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
               @x3
               @x3))
             ;; def=PulseCore.Preorder.fst(448,4-448,34); use=PulseCore.Preorder.fst(452,3-453,25)
             (=
              (FStar.PCM.op
               uu___253
               (PulseCore.Preorder.history uu___253 @x0 @x1)
               (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
               @x3
               @x3)
              @x2))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
            (and
             ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(449,15-449,19)
             (or
              label_2
              ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(452,3-453,25)
              (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x3)))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (PulseCore.Preorder.history uu___253 @x0 @x1))
                 ;; def=PulseCore.Preorder.fst(283,4-445,8); use=PulseCore.Preorder.fst(452,3-453,25)
                 (= @x3 @x4))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (PulseCore.Preorder.vhist uu___253 @x0 @x1))
                    ;; def=Prims.fst(160,41-160,42); use=PulseCore.Preorder.fst(452,3-453,25)
                    (= (PulseCore.Preorder.__proj__Current__item__h uu___253 @x0 @x1 @x3) @x5)
                    ;; def=PulseCore.Preorder.fst(444,41-444,51); use=PulseCore.Preorder.fst(452,3-453,25)
                    (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
                    ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                    (Valid
                     ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                     (FStar.Real.op_Less_Equals_Dot
                      (PulseCore.Preorder.__proj__Current__item__f uu___253 @x0 @x1 @x2)
                      (FStar.Real.one Dummy_value))))
                   ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(449,34-449,35)
                   (or
                    label_3
                    ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(452,3-453,25)
                    (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))))
                  :qid @query.3)))
               :qid @query.2))))
           (implies
            ;; def=PulseCore.Preorder.fst(446,4-449,35); use=PulseCore.Preorder.fst(452,3-453,25)
            (and
             ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(452,3-453,25)
             (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
             ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
             (Valid
              ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
              (FStar.PCM.composable
               uu___253
               (PulseCore.Preorder.history uu___253 @x0 @x1)
               (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
               @x3
               @x3))
             ;; def=PulseCore.Preorder.fst(448,4-448,34); use=PulseCore.Preorder.fst(452,3-453,25)
             (=
              (FStar.PCM.op
               uu___253
               (PulseCore.Preorder.history uu___253 @x0 @x1)
               (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
               @x3
               @x3)
              @x2)
             ;; def=PulseCore.Preorder.fst(449,4-449,35); use=PulseCore.Preorder.fst(452,3-453,25)
             (=
              (PulseCore.Preorder.__proj__Current__item__h uu___253 @x0 @x1 @x3)
              (PulseCore.Preorder.__proj__Current__item__h uu___253 @x0 @x1 @x2)))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
            (and
             (implies
              ;; def=PulseCore.Preorder.fst(444,41-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
              (and
               ;; def=PulseCore.Preorder.fst(444,41-444,51); use=PulseCore.Preorder.fst(452,3-453,25)
               (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
               ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
               (Valid
                ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                (FStar.Real.op_Less_Equals_Dot
                 (PulseCore.Preorder.__proj__Current__item__f uu___253 @x0 @x1 @x2)
                 (FStar.Real.one Dummy_value))))
              ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(450,27-450,28)
              (or
               label_4
               ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(452,3-453,25)
               (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e uu___253 @x0 @x1))
                 ;; def=PulseCore.Preorder.fst(289,16-444,26); use=PulseCore.Preorder.fst(452,3-453,25)
                 (= @x2 @x4))
                ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.Ghost.erased uu___253 @x0))
                    ;; def=PulseCore.Preorder.fst(440,39-450,29); use=PulseCore.Preorder.fst(452,3-453,25)
                    (= (PulseCore.Preorder.hval uu___253 @x0 @x1 @x2) @x5))
                   ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(450,42-450,46)
                   (or
                    label_5
                    ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(452,3-453,25)
                    (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x3))))
                  :qid @query.5)))
               :qid @query.4))))))
         :qid @query.1))
       ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(452,3-453,25)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e uu___253 @x0 @x1))
           ;; def=PulseCore.Preorder.fst(444,25-452,19); use=PulseCore.Preorder.fst(452,8-452,23)
           (= @x2 @x3))
          ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
          (and
           ;; def=PulseCore.Preorder.fst(452,3-453,25); use=PulseCore.Preorder.fst(452,3-453,25)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (PulseCore.Preorder.history uu___253 @x0 @x1))
              ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
              (and
               (implies
                ;; def=PulseCore.Preorder.fst(446,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
                (and
                 ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(452,3-453,25)
                 (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
                 ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
                  (FStar.PCM.composable
                   uu___253
                   (PulseCore.Preorder.history uu___253 @x0 @x1)
                   (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                   @x4
                   @x4)))
                ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(448,24-448,28)
                (or
                 label_6
                 ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(452,3-453,25)
                 (Valid
                  ;; def=FStar.PCM.fst(85,43-85,59); use=PulseCore.Preorder.fst(452,3-453,25)
                  (FStar.PCM.composable
                   uu___253
                   (PulseCore.Preorder.history uu___253 @x0 @x1)
                   (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                   @x4
                   @x4))))
               (implies
                ;; def=PulseCore.Preorder.fst(446,4-448,34); use=PulseCore.Preorder.fst(452,3-453,25)
                (and
                 ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(452,3-453,25)
                 (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
                 ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
                  (FStar.PCM.composable
                   uu___253
                   (PulseCore.Preorder.history uu___253 @x0 @x1)
                   (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                   @x4
                   @x4))
                 ;; def=PulseCore.Preorder.fst(448,4-448,34); use=PulseCore.Preorder.fst(452,3-453,25)
                 (=
                  (FStar.PCM.op
                   uu___253
                   (PulseCore.Preorder.history uu___253 @x0 @x1)
                   (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                   @x4
                   @x4)
                  @x2))
                ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
                (and
                 ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(449,15-449,19)
                 (or
                  label_7
                  ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(452,3-453,25)
                  (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x4)))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (PulseCore.Preorder.history uu___253 @x0 @x1))
                     ;; def=PulseCore.Preorder.fst(283,4-445,8); use=PulseCore.Preorder.fst(452,3-453,25)
                     (= @x4 @x5))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 (PulseCore.Preorder.vhist uu___253 @x0 @x1))
                        ;; def=Prims.fst(160,41-160,42); use=PulseCore.Preorder.fst(452,3-453,25)
                        (= (PulseCore.Preorder.__proj__Current__item__h uu___253 @x0 @x1 @x4) @x6)
                        ;; def=PulseCore.Preorder.fst(444,41-444,51); use=PulseCore.Preorder.fst(452,3-453,25)
                        (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
                        ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                        (Valid
                         ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                         (FStar.Real.op_Less_Equals_Dot
                          (PulseCore.Preorder.__proj__Current__item__f uu___253 @x0 @x1 @x2)
                          (FStar.Real.one Dummy_value))))
                       ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(449,34-449,35)
                       (or
                        label_8
                        ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(452,3-453,25)
                        (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))))
                      :qid @query.9)))
                   :qid @query.8))))
               (implies
                ;; def=PulseCore.Preorder.fst(446,4-449,35); use=PulseCore.Preorder.fst(452,3-453,25)
                (and
                 ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(452,3-453,25)
                 (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
                 ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(452,3-453,25)
                  (FStar.PCM.composable
                   uu___253
                   (PulseCore.Preorder.history uu___253 @x0 @x1)
                   (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                   @x4
                   @x4))
                 ;; def=PulseCore.Preorder.fst(448,4-448,34); use=PulseCore.Preorder.fst(452,3-453,25)
                 (=
                  (FStar.PCM.op
                   uu___253
                   (PulseCore.Preorder.history uu___253 @x0 @x1)
                   (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                   @x4
                   @x4)
                  @x2)
                 ;; def=PulseCore.Preorder.fst(449,4-449,35); use=PulseCore.Preorder.fst(452,3-453,25)
                 (=
                  (PulseCore.Preorder.__proj__Current__item__h uu___253 @x0 @x1 @x4)
                  (PulseCore.Preorder.__proj__Current__item__h uu___253 @x0 @x1 @x2)))
                ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
                (and
                 (implies
                  ;; def=PulseCore.Preorder.fst(444,41-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                  (and
                   ;; def=PulseCore.Preorder.fst(444,41-444,51); use=PulseCore.Preorder.fst(452,3-453,25)
                   (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))
                   ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                   (Valid
                    ;; def=PulseCore.Preorder.fst(444,55-444,77); use=PulseCore.Preorder.fst(452,3-453,25)
                    (FStar.Real.op_Less_Equals_Dot
                     (PulseCore.Preorder.__proj__Current__item__f uu___253 @x0 @x1 @x2)
                     (FStar.Real.one Dummy_value))))
                  ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(450,27-450,28)
                  (or
                   label_9
                   ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(452,3-453,25)
                   (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2))))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (Tm_refine_df207aa92b8447e04ea6d8e92e22155e uu___253 @x0 @x1))
                     ;; def=PulseCore.Preorder.fst(289,16-444,26); use=PulseCore.Preorder.fst(452,3-453,25)
                     (= @x2 @x5))
                    ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 (FStar.Ghost.erased uu___253 @x0))
                        ;; def=PulseCore.Preorder.fst(440,39-450,29); use=PulseCore.Preorder.fst(452,3-453,25)
                        (= (PulseCore.Preorder.hval uu___253 @x0 @x1 @x2) @x6))
                       ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(450,42-450,46)
                       (or
                        label_10
                        ;; def=PulseCore.Preorder.fst(283,4-283,11); use=PulseCore.Preorder.fst(452,3-453,25)
                        (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x4))))
                      :qid @query.11)))
                   :qid @query.10))))))
             :qid @query.7))
           (implies
            ;; def=PulseCore.Preorder.fst(452,8-452,19); use=PulseCore.Preorder.fst(452,8-452,19)
            (not
             ;; def=PulseCore.Preorder.fst(452,8-452,19); use=PulseCore.Preorder.fst(452,8-452,19)
             (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x3)))
            label_11)
           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(452,3-453,25)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 (PulseCore.Preorder.vhist uu___253 @x0 @x1))
              ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(452,3-453,25)
              (forall ((@x5 Term))
               (! (implies
                 (and
                  (HasType @x5 PulseCore.FractionalPermission.perm)
                  ;; def=PulseCore.Preorder.fst(452,8-452,19); use=PulseCore.Preorder.fst(452,8-452,19)
                  (= @x3 (PulseCore.Preorder.Current uu___253 @x0 @x1 @x4 @x5)))
                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(452,3-453,25)
                 (and
                  ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.Preorder.fst(453,14-453,25)
                  (or
                   label_12
                   ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.Preorder.fst(453,14-453,25)
                   (Valid
                    ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=PulseCore.Preorder.fst(453,14-453,25)
                    (FStar.Real.op_Greater_Dot
                     (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0))
                     (BoxReal 0.0))))
                  ;; def=Prims.fst(322,2-322,58); use=PulseCore.Preorder.fst(452,3-453,25)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 PulseCore.FractionalPermission.perm)
                      ;; def=Prims.fst(322,26-322,41); use=PulseCore.Preorder.fst(452,3-453,25)
                      (= @x6 (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0))))
                     ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(452,3-453,25)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 (PulseCore.Preorder.history uu___253 @x0 @x1))
                         ;; def=PulseCore.Preorder.fst(445,4-453,25); use=PulseCore.Preorder.fst(452,3-453,25)
                         (=
                          (PulseCore.Preorder.Current
                           uu___253
                           @x0
                           @x1
                           @x4
                           (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0)))
                          @x7))
                        ;; def=PulseCore.Preorder.fst(446,4-450,47); use=PulseCore.Preorder.fst(453,4-453,25)
                        (and
                         ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(453,4-453,25)
                         (or
                          label_13
                          ;; def=PulseCore.Preorder.fst(446,4-446,14); use=PulseCore.Preorder.fst(453,4-453,25)
                          (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___253 @x0 @x1 @x2)))
                         ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(453,4-453,25)
                         (or
                          label_14
                          ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(453,4-453,25)
                          (Valid
                           ;; def=PulseCore.Preorder.fst(447,4-447,36); use=PulseCore.Preorder.fst(453,4-453,25)
                           (FStar.PCM.composable
                            uu___253
                            (PulseCore.Preorder.history uu___253 @x0 @x1)
                            (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                            (PulseCore.Preorder.Current
                             uu___253
                             @x0
                             @x1
                             @x4
                             (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0)))
                            (PulseCore.Preorder.Current
                             uu___253
                             @x0
                             @x1
                             @x4
                             (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0))))))
                         ;; def=PulseCore.Preorder.fst(448,4-448,34); use=PulseCore.Preorder.fst(453,4-453,25)
                         (or
                          label_15
                          ;; def=PulseCore.Preorder.fst(448,4-448,34); use=PulseCore.Preorder.fst(453,4-453,25)
                          (=
                           (FStar.PCM.op
                            uu___253
                            (PulseCore.Preorder.history uu___253 @x0 @x1)
                            (PulseCore.Preorder.pcm_history uu___253 @x0 @x1)
                            (PulseCore.Preorder.Current
                             uu___253
                             @x0
                             @x1
                             @x4
                             (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0)))
                            (PulseCore.Preorder.Current
                             uu___253
                             @x0
                             @x1
                             @x4
                             (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0))))
                           @x2))
                         ;; def=PulseCore.Preorder.fst(449,4-449,35); use=PulseCore.Preorder.fst(453,4-453,25)
                         (or
                          label_16
                          ;; def=PulseCore.Preorder.fst(449,4-449,35); use=PulseCore.Preorder.fst(453,4-453,25)
                          (=
                           (PulseCore.Preorder.__proj__Current__item__h
                            uu___253
                            @x0
                            @x1
                            (PulseCore.Preorder.Current
                             uu___253
                             @x0
                             @x1
                             @x4
                             (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0))))
                           (PulseCore.Preorder.__proj__Current__item__h uu___253 @x0 @x1 @x2)))
                         ;; def=PulseCore.Preorder.fst(450,4-450,47); use=PulseCore.Preorder.fst(453,4-453,25)
                         (or
                          label_17
                          ;; def=PulseCore.Preorder.fst(450,4-450,47); use=PulseCore.Preorder.fst(453,4-453,25)
                          (Valid
                           ;; def=PulseCore.Preorder.fst(450,4-450,47); use=PulseCore.Preorder.fst(453,4-453,25)
                           (PulseCore.Preorder.history_val
                            uu___253
                            @x0
                            @x1
                            (PulseCore.Preorder.Current
                             uu___253
                             @x0
                             @x1
                             @x4
                             (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0)))
                            (PulseCore.Preorder.hval uu___253 @x0 @x1 @x2)
                            (PulseCore.Preorder.__proj__Current__item__f
                             uu___253
                             @x0
                             @x1
                             (PulseCore.Preorder.Current
                              uu___253
                              @x0
                              @x1
                              @x4
                              (FStar.Real.op_Slash_Dot @x5 (BoxReal 2.0)))))))))
                       :qid @query.15)))
                    :qid @query.14))))
                :qid @query.13)))
             :qid @query.12))))
         :qid @query.6))))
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

; QUERY ID: (PulseCore.Preorder.split_current, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun PulseCore.Preorder.property (Universe Term) Term)
; Equation for PulseCore.Preorder.property
;;; Fact-ids: Name PulseCore.Preorder.property; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(266,4-266,12); use=PulseCore.Preorder.fst(266,4-266,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (PulseCore.Preorder.property @u0 @x1) (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((PulseCore.Preorder.property @u0 @x1))
    :qid equation_PulseCore.Preorder.property))
  :named equation_PulseCore.Preorder.property))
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
;;; Fact-ids: Name PulseCore.Preorder.property; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(266,4-266,12); use=PulseCore.Preorder.fst(266,4-266,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (PulseCore.Preorder.property @u0 @x1) (Tm_type @u0)))
    :pattern ((PulseCore.Preorder.property @u0 @x1))
    :qid typing_PulseCore.Preorder.property))
  :named typing_PulseCore.Preorder.property))
(push) ;; push{1
; universe local constant
(declare-fun uu___114 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a) (f: PulseCore.Preorder.property a).
;   (* - Could not prove post-condition *)
;   forall (history: PulseCore.Preorder.history a p).
;     (* - Could not prove post-condition *)
;     forall (k: Prims.pure_post Prims.prop).
;       (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;       (~(Witnessed? history) /\ ~(Current? history) ==> Prims.l_False) /\
;       (forall (b: PulseCore.Preorder.hist p).
;           history == PulseCore.Preorder.Witnessed b ==>
;           Cons? b ==> PulseCore.Preorder.qhistory p b ==> Cons? b) /\
;       (~(Witnessed? history) ==>
;         (forall (b: PulseCore.Preorder.vhist p) (b: PulseCore.FractionalPermission.perm).
;             history == PulseCore.Preorder.Current b b ==> Current? history))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_fact’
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
       (HasType @x0 (Tm_type uu___114))
       (HasType @x1 (FStar.Preorder.preorder uu___114 @x0))
       (HasType @x2 (PulseCore.Preorder.property uu___114 @x0)))
      ;; def=PulseCore.Preorder.fst(457,4-460,39); use=PulseCore.Preorder.fst(457,4-460,39)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (PulseCore.Preorder.history uu___114 @x0 @x1))
         ;; def=PulseCore.Preorder.fst(457,4-460,39); use=PulseCore.Preorder.fst(457,4-460,39)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.prop))
             ;; def=Prims.fst(368,29-368,90); use=PulseCore.Preorder.fst(458,6-460,39)
             (forall ((@x5 Term))
              (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(458,6-460,39)
               (Valid
                ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(458,6-460,39)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.3)))
            ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(458,6-460,39)
            (and
             (implies
              ;; def=PulseCore.Preorder.fst(457,8-457,15); use=PulseCore.Preorder.fst(458,12-458,19)
              (and
               ;; def=PulseCore.Preorder.fst(457,8-457,15); use=PulseCore.Preorder.fst(458,12-458,19)
               (not
                ;; def=PulseCore.Preorder.fst(457,8-457,15); use=PulseCore.Preorder.fst(458,12-458,19)
                (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Witnessed uu___114 @x0 @x1 @x3)))
               ;; def=PulseCore.Preorder.fst(457,8-457,15); use=PulseCore.Preorder.fst(458,12-458,19)
               (not
                ;; def=PulseCore.Preorder.fst(457,8-457,15); use=PulseCore.Preorder.fst(458,12-458,19)
                (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___114 @x0 @x1 @x3))))
              label_1)
             ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(458,6-460,39)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 (PulseCore.Preorder.hist uu___114 @x0 @x1))
                 ;; def=PulseCore.Preorder.fst(457,8-459,19); use=PulseCore.Preorder.fst(458,12-459,19)
                 (= @x3 (PulseCore.Preorder.Witnessed uu___114 @x0 @x1 @x5))
                 ;; def=PulseCore.Preorder.fst(459,23-459,30); use=PulseCore.Preorder.fst(459,23-459,30)
                 (BoxBool_proj_0 (Prims.uu___is_Cons uu___114 @x0 @x5))
                 ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(459,46-459,47)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(459,46-459,47)
                  (PulseCore.Preorder.qhistory uu___114 @x0 @x1 @x5)))
                ;; def=Prims.fst(578,4-578,8); use=PulseCore.Preorder.fst(459,46-459,47)
                (or
                 label_2
                 ;; def=Prims.fst(578,4-578,8); use=PulseCore.Preorder.fst(459,46-459,47)
                 (BoxBool_proj_0 (Prims.uu___is_Cons uu___114 @x0 @x5))))
               :qid @query.4))
             (implies
              ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(458,6-460,39)
              (not
               ;; def=PulseCore.Preorder.fst(457,8-457,15); use=PulseCore.Preorder.fst(458,12-458,19)
               (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Witnessed uu___114 @x0 @x1 @x3)))
              ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(458,6-460,39)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 (PulseCore.Preorder.vhist uu___114 @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(458,6-460,39)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 PulseCore.FractionalPermission.perm)
                     ;; def=PulseCore.Preorder.fst(457,8-460,19); use=PulseCore.Preorder.fst(458,12-460,19)
                     (= @x3 (PulseCore.Preorder.Current uu___114 @x0 @x1 @x5 @x6)))
                    ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(460,31-460,38)
                    (or
                     label_3
                     ;; def=PulseCore.Preorder.fst(289,30-289,40); use=PulseCore.Preorder.fst(460,31-460,38)
                     (BoxBool_proj_0 (PulseCore.Preorder.uu___is_Current uu___114 @x0 @x1 @x3))))
                   :qid @query.6)))
                :qid @query.5)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Preorder.lift_fact, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Preorder.predicate (Universe Term) Term)
(declare-fun FStar.Preorder.stable (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.lift_fact (Universe Term Term Term) Term)
(declare-fun PulseCore.Preorder.preorder_of_pcm (Universe Term Term) Term)
(declare-fun Tm_abs_079ee7b687502e13def56094311f43e8 (Term Universe Term) Term)
(declare-fun Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_94561543b8bfb3cb4ddf4c892519b411 (Universe Term Term Term) Term)
(declare-fun Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 (Term Universe Term Term) Term)
(declare-fun Tm_abs_e8793f5407c5f299060fd93f377f2013 (Term Universe Term Term Term) Term)
; q: preorder a -> Prims.GTot prop
(declare-fun Tm_arrow_fd551f184755f187d3bc134188742643 (Universe Term) Term)
; interpretation_Tm_arrow_fd551f184755f187d3bc134188742643
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(45,23-45,33); use=PulseCore.Preorder.fst(45,20-45,34)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fd551f184755f187d3bc134188742643 @u1 @x2))
     (and
      ;; def=PulseCore.Preorder.fst(45,23-45,33); use=PulseCore.Preorder.fst(45,20-45,34)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_fd551f184755f187d3bc134188742643.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fd551f184755f187d3bc134188742643 @u1 @x2)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_fd551f184755f187d3bc134188742643))
  :named PulseCore.Preorder_interpretation_Tm_arrow_fd551f184755f187d3bc134188742643))
; Equation for FStar.Preorder.stable
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(35,4-35,10); use=FStar.Preorder.fst(35,4-35,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Preorder.stable @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.Preorder.stable @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.Preorder.stable))
  :named defn_equation_FStar.Preorder.stable))
; Equation for FStar.Preorder.predicate
;;; Fact-ids: Name FStar.Preorder.predicate; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(22,5-22,14); use=FStar.Preorder.fst(22,5-22,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.predicate @u0 @x1) (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x1 @u0))
    :pattern ((FStar.Preorder.predicate @u0 @x1))
    :qid equation_FStar.Preorder.predicate))
  :named equation_FStar.Preorder.predicate))
; Equation for FStar.Preorder.stable
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(35,4-35,10); use=FStar.Preorder.fst(35,4-35,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.Preorder.stable @u0 @x1 @x2 @x3))
     ;; def=FStar.Preorder.fst(36,2-36,46); use=FStar.Preorder.fst(36,2-36,46)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(36,23-36,26); use=FStar.Preorder.fst(36,23-36,26)
         (Valid
          ;; def=FStar.Preorder.fst(36,23-36,26); use=FStar.Preorder.fst(36,23-36,26)
          (ApplyTT @x2 @x4))
         ;; def=FStar.Preorder.fst(36,30-36,37); use=FStar.Preorder.fst(36,30-36,37)
         (Valid
          ;; def=FStar.Preorder.fst(36,30-36,37); use=FStar.Preorder.fst(36,30-36,37)
          (ApplyTT (ApplyTT @x3 @x4) @x5)))
        ;; def=FStar.Preorder.fst(36,43-36,46); use=FStar.Preorder.fst(36,43-36,46)
        (Valid
         ;; def=FStar.Preorder.fst(36,43-36,46); use=FStar.Preorder.fst(36,43-36,46)
         (ApplyTT @x2 @x5)))
       :qid equation_FStar.Preorder.stable.1)))
    :pattern ((FStar.Preorder.stable @u0 @x1 @x2 @x3))
    :qid equation_FStar.Preorder.stable))
  :named equation_FStar.Preorder.stable))
; Equation for PulseCore.Preorder.lift_fact
;;; Fact-ids: Name PulseCore.Preorder.lift_fact; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(455,4-455,13); use=PulseCore.Preorder.fst(455,4-455,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (PulseCore.Preorder.lift_fact @u0 @x1 @x2 @x3)
     (Tm_abs_94561543b8bfb3cb4ddf4c892519b411 @u0 @x1 @x2 @x3))
    :pattern ((PulseCore.Preorder.lift_fact @u0 @x1 @x2 @x3))
    :qid equation_PulseCore.Preorder.lift_fact))
  :named equation_PulseCore.Preorder.lift_fact))
; Equation for PulseCore.Preorder.preorder_of_pcm
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(44,4-44,19); use=PulseCore.Preorder.fst(44,4-44,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2)
     (Tm_abs_079ee7b687502e13def56094311f43e8 @x1 @u0 @x2))
    :pattern ((PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2))
    :qid equation_PulseCore.Preorder.preorder_of_pcm))
  :named equation_PulseCore.Preorder.preorder_of_pcm))
; interpretation_Tm_abs_079ee7b687502e13def56094311f43e8
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_079ee7b687502e13def56094311f43e8 @x2 @u3 @x4) @x0) @x1)
     (Prims.l_Forall
      @u3
      (FStar.Preorder.preorder @u3 @x2)
      (Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u3 @x2 @x4 @x0 @x1)))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_079ee7b687502e13def56094311f43e8 @x2 @u3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_079ee7b687502e13def56094311f43e8))
  :named interpretation_Tm_abs_079ee7b687502e13def56094311f43e8))
; interpretation_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (PulseCore.Preorder.induces_preorder @u1 @x2 @x3 @x0)
      (ApplyTT (ApplyTT @x0 @x4) @x5)))
    :pattern ((ApplyTT (Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b))
  :named interpretation_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b))
; interpretation_Tm_abs_94561543b8bfb3cb4ddf4c892519b411
;;; Fact-ids: Name PulseCore.Preorder.lift_fact; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(458,6-460,39); use=PulseCore.Preorder.fst(458,6-460,39)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_94561543b8bfb3cb4ddf4c892519b411 @u1 @x2 @x3 @x4) @x0)
     (let ((@lb5 @x0))
      (ite
       (is-PulseCore.Preorder.Witnessed @lb5)
       (Prims.l_and
        (Prims.b2t (Prims.uu___is_Cons @u1 @x2 (PulseCore.Preorder.Witnessed_@_0 @lb5)))
        (ApplyTT @x4 (Prims.__proj__Cons__item__hd @u1 @x2 (PulseCore.Preorder.Witnessed_@_0 @lb5))))
       (ite
        (is-PulseCore.Preorder.Current @lb5)
        (ApplyTT @x4 (FStar.Ghost.reveal @u1 @x2 (PulseCore.Preorder.hval @u1 @x2 @x3 @x0)))
        Tm_unit))))
    :pattern ((ApplyTT (Tm_abs_94561543b8bfb3cb4ddf4c892519b411 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_94561543b8bfb3cb4ddf4c892519b411))
  :named interpretation_Tm_abs_94561543b8bfb3cb4ddf4c892519b411))
; interpretation_Tm_abs_ced7f6f0882bf115ddcd896e46d1b651
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(36,15-36,46); use=FStar.Preorder.fst(36,15-36,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_e8793f5407c5f299060fd93f377f2013 @x1 @u2 @x3 @x0 @x4)))
    :pattern ((ApplyTT (Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_ced7f6f0882bf115ddcd896e46d1b651))
  :named interpretation_Tm_abs_ced7f6f0882bf115ddcd896e46d1b651))
; interpretation_Tm_abs_e8793f5407c5f299060fd93f377f2013
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(36,15-36,46); use=FStar.Preorder.fst(36,15-36,46)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_e8793f5407c5f299060fd93f377f2013 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp (Prims.l_and (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x5 @x4) @x0)) (ApplyTT @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_e8793f5407c5f299060fd93f377f2013 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_e8793f5407c5f299060fd93f377f2013))
  :named interpretation_Tm_abs_e8793f5407c5f299060fd93f377f2013))
; kinding_Tm_arrow_fd551f184755f187d3bc134188742643
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(45,23-45,33); use=PulseCore.Preorder.fst(45,20-45,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_fd551f184755f187d3bc134188742643 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_fd551f184755f187d3bc134188742643 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_fd551f184755f187d3bc134188742643))
  :named kinding_Tm_arrow_fd551f184755f187d3bc134188742643))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       @u0
       (FStar.Preorder.preorder @u0 @x1)
       (Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u0 @x1 @x2 @x3 @x4)))
     ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
     (forall ((@x5 Term))
      (! (implies
        (and
         (HasType @x5 (FStar.Preorder.preorder @u0 @x1))
         ;; def=PulseCore.Preorder.fst(45,36-45,56); use=PulseCore.Preorder.fst(45,36-45,56)
         (Valid
          ;; def=PulseCore.Preorder.fst(45,36-45,56); use=PulseCore.Preorder.fst(45,36-45,56)
          (PulseCore.Preorder.induces_preorder @u0 @x1 @x2 @x5)))
        ;; def=PulseCore.Preorder.fst(45,61-45,66); use=PulseCore.Preorder.fst(45,61-45,66)
        (Valid
         ;; def=PulseCore.Preorder.fst(45,61-45,66); use=PulseCore.Preorder.fst(45,61-45,66)
         (ApplyTT (ApplyTT @x5 @x3) @x4)))
       :qid l_quant_interp_0e8779a56530e312d1d57e1ce8e4be2f.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        @u0
        (FStar.Preorder.preorder @u0 @x1)
        (Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_0e8779a56530e312d1d57e1ce8e4be2f))
  :named l_quant_interp_0e8779a56530e312d1d57e1ce8e4be2f))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(36,2-36,46); use=FStar.Preorder.fst(36,2-36,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 @x1 @u0 @x2 @x3)))
     ;; def=FStar.Preorder.fst(36,2-36,46); use=FStar.Preorder.fst(36,2-36,46)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         (HasType @x5 @x1)
         ;; def=FStar.Preorder.fst(36,23-36,26); use=FStar.Preorder.fst(36,23-36,26)
         (Valid
          ;; def=FStar.Preorder.fst(36,23-36,26); use=FStar.Preorder.fst(36,23-36,26)
          (ApplyTT @x2 @x4))
         ;; def=FStar.Preorder.fst(36,30-36,37); use=FStar.Preorder.fst(36,30-36,37)
         (Valid
          ;; def=FStar.Preorder.fst(36,30-36,37); use=FStar.Preorder.fst(36,30-36,37)
          (ApplyTT (ApplyTT @x3 @x4) @x5)))
        ;; def=FStar.Preorder.fst(36,43-36,46); use=FStar.Preorder.fst(36,43-36,46)
        (Valid
         ;; def=FStar.Preorder.fst(36,43-36,46); use=FStar.Preorder.fst(36,43-36,46)
         (ApplyTT @x2 @x5)))
       :qid l_quant_interp_4eb41407bfdfd95a303333b35c5f22f7.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_4eb41407bfdfd95a303333b35c5f22f7))
  :named l_quant_interp_4eb41407bfdfd95a303333b35c5f22f7))
; free var typing
;;; Fact-ids: Name FStar.Preorder.predicate; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(22,5-22,14); use=FStar.Preorder.fst(22,5-22,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Preorder.predicate @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.predicate @u0 @x1))
    :qid typing_FStar.Preorder.predicate))
  :named typing_FStar.Preorder.predicate))
; free var typing
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(35,4-35,10); use=FStar.Preorder.fst(35,4-35,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.predicate @u0 @x1))
      (HasType @x3 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a @u0 @x1)))
     (HasType (FStar.Preorder.stable @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Preorder.stable @u0 @x1 @x2 @x3))
    :qid typing_FStar.Preorder.stable))
  :named typing_FStar.Preorder.stable))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.lift_fact; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(455,4-455,13); use=PulseCore.Preorder.fst(455,4-455,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.property @u0 @x1)))
     (HasType
      (PulseCore.Preorder.lift_fact @u0 @x1 @x2 @x3)
      (PulseCore.Preorder.property @u0 (PulseCore.Preorder.history @u0 @x1 @x2))))
    :pattern ((PulseCore.Preorder.lift_fact @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.lift_fact))
  :named typing_PulseCore.Preorder.lift_fact))
; free var typing
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(44,4-44,19); use=PulseCore.Preorder.fst(44,4-44,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2) (FStar.Preorder.preorder @u0 @x1)))
    :pattern ((PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2))
    :qid typing_PulseCore.Preorder.preorder_of_pcm))
  :named typing_PulseCore.Preorder.preorder_of_pcm))
; typing_Tm_abs_079ee7b687502e13def56094311f43e8
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_079ee7b687502e13def56094311f43e8 @x0 @u1 @x2)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_079ee7b687502e13def56094311f43e8 @x0 @u1 @x2))
    :qid typing_Tm_abs_079ee7b687502e13def56094311f43e8))
  :named typing_Tm_abs_079ee7b687502e13def56094311f43e8))
; typing_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_fd551f184755f187d3bc134188742643 @u0 @x1))
    :pattern ((Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b))
  :named typing_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b))
; typing_Tm_abs_94561543b8bfb3cb4ddf4c892519b411
;;; Fact-ids: Name PulseCore.Preorder.lift_fact; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(458,6-460,39); use=PulseCore.Preorder.fst(458,6-460,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_94561543b8bfb3cb4ddf4c892519b411 @u0 @x1 @x2 @x3)
     (Tm_arrow_8bfc7956475513eba3ab6a499476ffe7 @u0 @x1 @x2))
    :pattern ((Tm_abs_94561543b8bfb3cb4ddf4c892519b411 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_94561543b8bfb3cb4ddf4c892519b411))
  :named typing_Tm_abs_94561543b8bfb3cb4ddf4c892519b411))
; typing_Tm_abs_ced7f6f0882bf115ddcd896e46d1b651
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(36,15-36,46); use=FStar.Preorder.fst(36,15-36,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_ced7f6f0882bf115ddcd896e46d1b651))
  :named typing_Tm_abs_ced7f6f0882bf115ddcd896e46d1b651))
; typing_Tm_abs_e8793f5407c5f299060fd93f377f2013
;;; Fact-ids: Name FStar.Preorder.stable; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(36,15-36,46); use=FStar.Preorder.fst(36,15-36,46)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_e8793f5407c5f299060fd93f377f2013 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e8793f5407c5f299060fd93f377f2013 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_e8793f5407c5f299060fd93f377f2013))
  :named typing_Tm_abs_e8793f5407c5f299060fd93f377f2013))
(push) ;; push{1
; universe local constant
(declare-fun uu___267 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_ce684b67c061157df1d35d2ea088140c (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(462,30-462,71); use=PulseCore.Preorder.fst(462,30-462,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ce684b67c061157df1d35d2ea088140c @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ce684b67c061157df1d35d2ea088140c @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ce684b67c061157df1d35d2ea088140c))
  :named refinement_kinding_Tm_refine_ce684b67c061157df1d35d2ea088140c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(462,30-462,71); use=PulseCore.Preorder.fst(462,30-462,71)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ce684b67c061157df1d35d2ea088140c @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.property @u2 @x3))
      ;; def=PulseCore.Preorder.fst(462,44-462,69); use=PulseCore.Preorder.fst(462,44-462,69)
      (Valid
       ;; def=PulseCore.Preorder.fst(462,44-462,69); use=PulseCore.Preorder.fst(462,44-462,69)
       (FStar.Preorder.stable @u2 @x3 @x1 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ce684b67c061157df1d35d2ea088140c @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ce684b67c061157df1d35d2ea088140c))
  :named refinement_interpretation_Tm_refine_ce684b67c061157df1d35d2ea088140c))
; haseq for Tm_refine_ce684b67c061157df1d35d2ea088140c
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(462,30-462,71); use=PulseCore.Preorder.fst(462,30-462,71)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ce684b67c061157df1d35d2ea088140c @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.property @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ce684b67c061157df1d35d2ea088140c @u0 @x1 @x2))))
    :qid haseqTm_refine_ce684b67c061157df1d35d2ea088140c))
  :named haseqTm_refine_ce684b67c061157df1d35d2ea088140c))
; Encoding query formula : forall (a: Type)
;   (p: rel: FStar.Preorder.relation a {FStar.Preorder.preorder_rel rel})
;   (f: PulseCore.Preorder.property a {FStar.Preorder.stable f p}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Preorder.stable (PulseCore.Preorder.lift_fact f)
;           (PulseCore.Preorder.preorder_of_pcm PulseCore.Preorder.pcm_history) ==>
;         p pure_result) ==>
;     FStar.Preorder.stable (PulseCore.Preorder.lift_fact f) PulseCore.Preorder.pcm_history_preorder /\
;     (forall (pure_result: Prims.unit).
;         FStar.Preorder.stable (PulseCore.Preorder.lift_fact f)
;           PulseCore.Preorder.pcm_history_preorder ==>
;         (forall (pure_result: Prims.unit).
;             PulseCore.Preorder.induces_preorder PulseCore.Preorder.pcm_history
;               PulseCore.Preorder.pcm_history_preorder ==>
;             FStar.Preorder.stable (PulseCore.Preorder.lift_fact f)
;               PulseCore.Preorder.pcm_history_preorder /\
;             PulseCore.Preorder.induces_preorder PulseCore.Preorder.pcm_history
;               PulseCore.Preorder.pcm_history_preorder /\
;             (forall (pure_result: Prims.unit).
;                 FStar.Preorder.stable (PulseCore.Preorder.lift_fact f)
;                   (PulseCore.Preorder.preorder_of_pcm PulseCore.Preorder.pcm_history) ==>
;                 p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lift_fact_is_stable’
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
       (HasType @x0 (Tm_type uu___267))
       (HasType @x1 (Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a uu___267 @x0))
       (HasType @x2 (Tm_refine_ce684b67c061157df1d35d2ea088140c uu___267 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(466,4-468,75)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=PulseCore.Preorder.fst(463,10-465,63); use=PulseCore.Preorder.fst(466,4-468,75)
              (or
               label_2
               ;; def=PulseCore.Preorder.fst(463,10-465,63); use=PulseCore.Preorder.fst(466,4-468,75)
               (Valid
                ;; def=PulseCore.Preorder.fst(463,10-465,63); use=PulseCore.Preorder.fst(466,4-468,75)
                (FStar.Preorder.stable
                 uu___267
                 (PulseCore.Preorder.history uu___267 @x0 @x1)
                 (PulseCore.Preorder.lift_fact uu___267 @x0 @x1 @x2)
                 (PulseCore.Preorder.preorder_of_pcm
                  uu___267
                  (PulseCore.Preorder.history uu___267 @x0 @x1)
                  (PulseCore.Preorder.pcm_history uu___267 @x0 @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(466,4-468,75)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(466,4-468,75)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(466,4-468,75)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(466,4-468,75)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(466,4-466,10)
         (and
          ;; def=PulseCore.Preorder.fst(466,11-466,84); use=PulseCore.Preorder.fst(466,4-466,10)
          (or
           label_3
           ;; def=PulseCore.Preorder.fst(466,11-466,84); use=PulseCore.Preorder.fst(466,4-466,10)
           (Valid
            ;; def=PulseCore.Preorder.fst(466,11-466,84); use=PulseCore.Preorder.fst(466,4-466,10)
            (FStar.Preorder.stable
             uu___267
             (PulseCore.Preorder.history uu___267 @x0 @x1)
             (PulseCore.Preorder.lift_fact uu___267 @x0 @x1 @x2)
             (PulseCore.Preorder.pcm_history_preorder uu___267 @x0 @x1))))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(466,4-466,10)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.unit)
              ;; def=PulseCore.Preorder.fst(466,11-466,84); use=PulseCore.Preorder.fst(466,4-466,10)
              (Valid
               ;; def=PulseCore.Preorder.fst(466,11-466,84); use=PulseCore.Preorder.fst(466,4-466,10)
               (FStar.Preorder.stable
                uu___267
                (PulseCore.Preorder.history uu___267 @x0 @x1)
                (PulseCore.Preorder.lift_fact uu___267 @x0 @x1 @x2)
                (PulseCore.Preorder.pcm_history_preorder uu___267 @x0 @x1))))
             ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(467,4-467,32)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (HasType @x5 Prims.unit)
                 ;; def=PulseCore.Preorder.fst(394,10-395,59); use=PulseCore.Preorder.fst(467,4-467,32)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(394,10-395,59); use=PulseCore.Preorder.fst(467,4-467,32)
                  (PulseCore.Preorder.induces_preorder
                   uu___267
                   (PulseCore.Preorder.history uu___267 @x0 @x1)
                   (PulseCore.Preorder.pcm_history uu___267 @x0 @x1)
                   (PulseCore.Preorder.pcm_history_preorder uu___267 @x0 @x1))))
                ;; def=Prims.fst(409,29-409,97); use=PulseCore.Preorder.fst(468,4-468,13)
                (and
                 ;; def=PulseCore.Preorder.fst(59,14-59,27); use=PulseCore.Preorder.fst(468,4-468,13)
                 (or
                  label_4
                  ;; def=PulseCore.Preorder.fst(59,14-59,27); use=PulseCore.Preorder.fst(468,4-468,13)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(59,14-59,27); use=PulseCore.Preorder.fst(468,4-468,13)
                   (FStar.Preorder.stable
                    uu___267
                    (PulseCore.Preorder.history uu___267 @x0 @x1)
                    (PulseCore.Preorder.lift_fact uu___267 @x0 @x1 @x2)
                    (PulseCore.Preorder.pcm_history_preorder uu___267 @x0 @x1))))
                 ;; def=PulseCore.Preorder.fst(60,14-60,34); use=PulseCore.Preorder.fst(468,4-468,13)
                 (or
                  label_5
                  ;; def=PulseCore.Preorder.fst(60,14-60,34); use=PulseCore.Preorder.fst(468,4-468,13)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(60,14-60,34); use=PulseCore.Preorder.fst(468,4-468,13)
                   (PulseCore.Preorder.induces_preorder
                    uu___267
                    (PulseCore.Preorder.history uu___267 @x0 @x1)
                    (PulseCore.Preorder.pcm_history uu___267 @x0 @x1)
                    (PulseCore.Preorder.pcm_history_preorder uu___267 @x0 @x1))))
                 ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(468,4-468,13)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=PulseCore.Preorder.fst(61,14-61,45); use=PulseCore.Preorder.fst(468,4-468,13)
                     (Valid
                      ;; def=PulseCore.Preorder.fst(61,14-61,45); use=PulseCore.Preorder.fst(468,4-468,13)
                      (FStar.Preorder.stable
                       uu___267
                       (PulseCore.Preorder.history uu___267 @x0 @x1)
                       (PulseCore.Preorder.lift_fact uu___267 @x0 @x1 @x2)
                       (PulseCore.Preorder.preorder_of_pcm
                        uu___267
                        (PulseCore.Preorder.history uu___267 @x0 @x1)
                        (PulseCore.Preorder.pcm_history uu___267 @x0 @x1)))))
                    ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(468,4-468,13)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(468,4-468,13)
                     (ApplyTT @x3 @x6)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Preorder.lift_fact_is_stable, 1)
; STATUS: unsat
