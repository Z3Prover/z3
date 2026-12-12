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

; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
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
(declare-fun FStar.Pervasives.Native.None (Universe Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.None_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.None_@a (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.Some (Universe Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Some_@v (Term) Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.Preorder.preorder (Universe Term) Term)
(declare-fun FStar.Preorder.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.Preorder.reflexive (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Preorder.transitive (Universe Term Term) Term)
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
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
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
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_carrier (Universe Term Term) Term)
(declare-fun PulseCore.FractionalPermission.perm () Term)
(declare-fun PulseCore.Preorder.extends (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.extends@tok (Universe) Term)
(declare-fun PulseCore.Preorder.extends_ (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.extends_.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.extends_@tok (Universe) Term)
(declare-fun PulseCore.Preorder.hist (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.qhistory (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.qhistory.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
; FStar.Preorder.preorder (hist q)
(declare-fun Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 (Universe) Term)
; h0: hist q -> h1: hist q -> Prims.prop
(declare-fun Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 (Universe) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_588475a4f32aab63f8300c00cddd4868 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a (Universe Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f001a15dbb3398df80eb881866d70917 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.None ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 108)
  (=
   __@x0
   (FStar.Pervasives.Native.None
    (FStar.Pervasives.Native.None_@0 __@x0)
    (FStar.Pervasives.Native.None_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Native.Some ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 113)
  (=
   __@x0
   (FStar.Pervasives.Native.Some
    (FStar.Pervasives.Native.Some_@0 __@x0)
    (FStar.Pervasives.Native.Some_@a __@x0)
    (FStar.Pervasives.Native.Some_@v __@x0)))))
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
;;; Fact-ids: Name PulseCore.Preorder.extend_history; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_5b7aa296a0e44edafd68c2a9d0406d8c))
  :named @kick_partial_app_5b7aa296a0e44edafd68c2a9d0406d8c))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_5f1c21b48ea36e970fd3b9fa2d3b7752))
  :named @kick_partial_app_5f1c21b48ea36e970fd3b9fa2d3b7752))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_60072826180b1188fc723ea8aa3ac356))
  :named @kick_partial_app_60072826180b1188fc723ea8aa3ac356))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_history_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_63df1c635f3bb61f814cd306b213272c))
  :named @kick_partial_app_63df1c635f3bb61f814cd306b213272c))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_related_head; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_7e9c8ee2d8c7d2a4e39ca6db37881efe))
  :named @kick_partial_app_7e9c8ee2d8c7d2a4e39ca6db37881efe))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_length_eq; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_873d26e96dd7d9ec0aa1a1cc4943f09c))
  :named @kick_partial_app_873d26e96dd7d9ec0aa1a1cc4943f09c))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_d46cc171c8666ebc7ef84e6c489fdfc1))
  :named @kick_partial_app_d46cc171c8666ebc7ef84e6c489fdfc1))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.extends_disjunction; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_dd84920438b22605b5660cef42fb2398))
  :named @kick_partial_app_dd84920438b22605b5660cef42fb2398))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_fce076db876d2295d13a34e938115000))
  :named @kick_partial_app_fce076db876d2295d13a34e938115000))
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
; Assumption: FStar.Pervasives.Native.option__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.Native.option__uu___haseq; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1)))
      :qid assumption_FStar.Pervasives.Native.option__uu___haseq.1))
    :qid assumption_FStar.Pervasives.Native.option__uu___haseq))
  :named assumption_FStar.Pervasives.Native.option__uu___haseq))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,22-54,30); use=FStar.Pervasives.Native.fst(54,22-54,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 132 (Term_constr_id (FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.Mktuple2 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple2))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple2))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 108 (Term_constr_id (FStar.Pervasives.Native.None @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.None))
  :named constructor_distinct_FStar.Pervasives.Native.None))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= 113 (Term_constr_id (FStar.Pervasives.Native.Some @u0 @x1 @x2)))
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid constructor_distinct_FStar.Pervasives.Native.Some))
  :named constructor_distinct_FStar.Pervasives.Native.Some))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 101 (Term_constr_id (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid constructor_distinct_FStar.Pervasives.Native.option))
  :named constructor_distinct_FStar.Pervasives.Native.option))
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
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x3)))
    :qid data_elim_FStar.Pervasives.Native.None))
  :named data_elim_FStar.Pervasives.Native.None))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (and (HasTypeFuel @u0 @x4 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid data_elim_FStar.Pervasives.Native.Some))
  :named data_elim_FStar.Pervasives.Native.Some))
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
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.None @u1 @x2)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.None @u1 @x2)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.None@tok))
  :named data_typing_intro_FStar.Pervasives.Native.None@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasTypeFuel @u0 @x2 (Tm_type @u1)) (HasTypeFuel @u0 @x3 @x2))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x2)))
    :qid data_typing_intro_FStar.Pervasives.Native.Some@tok))
  :named data_typing_intro_FStar.Pervasives.Native.Some@tok))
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
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.None @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.None))
  :named disc_equation_FStar.Pervasives.Native.None))
; Discriminator equation
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2)
     (BoxBool (is-FStar.Pervasives.Native.Some @x2)))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid disc_equation_FStar.Pervasives.Native.Some))
  :named disc_equation_FStar.Pervasives.Native.Some))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Cons @u0 @x1 @x2) (BoxBool (is-Prims.Cons @x2)))
    :pattern ((Prims.uu___is_Cons @u0 @x1 @x2))
    :qid disc_equation_Prims.Cons))
  :named disc_equation_Prims.Cons))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_carrier
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_carrier; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16); use=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
     (FStar.Pervasives.Native.tuple2
      U_zero
      @u0
      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
      (PulseCore.Preorder.hist @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 126 (Term_constr_id (FStar.Pervasives.Native.tuple2@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.Native.tuple2@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.Native.tuple2@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple2@tok))
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
; inversion axiom
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3))
     (or
      (and
       (is-FStar.Pervasives.Native.None @x1)
       (= @u2 (FStar.Pervasives.Native.None_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.None_@a @x1)))
      (and
       (is-FStar.Pervasives.Native.Some @x1)
       (= @u2 (FStar.Pervasives.Native.Some_@0 @x1))
       (= @x3 (FStar.Pervasives.Native.Some_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.Native.option @u2 @x3)))
    :qid fuel_guarded_inversion_FStar.Pervasives.Native.option))
  :named fuel_guarded_inversion_FStar.Pervasives.Native.option))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (and
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe))
    (! (IsTotFun (FStar.Pervasives.Native.option@tok @u0))
     :pattern ((FStar.Pervasives.Native.option@tok @u0))
     :qid kinding_FStar.Pervasives.Native.option@tok))
   ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (FStar.Pervasives.Native.option @u0 @x1) (Tm_type @u0)))
     :pattern ((FStar.Pervasives.Native.option @u0 @x1))
     :qid kinding_FStar.Pervasives.Native.option@tok.1)))
  :named kinding_FStar.Pervasives.Native.option@tok))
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
; kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172
;;; Fact-ids: Name PulseCore.Preorder.extends; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(110,17-110,62); use=PulseCore.Preorder.fst(110,17-110,62)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
  :named kinding_Tm_arrow_19e1c6cbc2fb4ee83db95f2c5765f172))
; kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
  :named kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,12-24,44); use=FStar.PCM.fst(24,30-24,44)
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
; Lemma: FStar.Pervasives.invertOption
;;; Fact-ids: Name FStar.Pervasives.invertOption; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.Pervasives.fsti(581,37-581,79); use=FStar.Pervasives.fsti(581,37-581,79)
     (forall ((@x2 Term))
      (! (implies
        (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1))
        ;; def=FStar.Pervasives.fsti(581,60-581,78); use=FStar.Pervasives.fsti(581,60-581,78)
        (or
         ;; def=FStar.Pervasives.fsti(581,60-581,67); use=FStar.Pervasives.fsti(581,60-581,67)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
         ;; def=FStar.Pervasives.fsti(581,71-581,78); use=FStar.Pervasives.fsti(581,71-581,78)
         (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))))
       :qid lemma_FStar.Pervasives.invertOption.1)))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid lemma_FStar.Pervasives.invertOption))
  :named lemma_FStar.Pervasives.invertOption))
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
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@0 (FStar.Pervasives.Native.None @u0 @x1)) @u0)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@0))
  :named projection_inverse_FStar.Pervasives.Native.None_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Pervasives.Native.None_@a (FStar.Pervasives.Native.None @u0 @x1)) @x1)
    :pattern ((FStar.Pervasives.Native.None @u0 @x1))
    :qid projection_inverse_FStar.Pervasives.Native.None_@a))
  :named projection_inverse_FStar.Pervasives.Native.None_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@0 (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @u0)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@0))
  :named projection_inverse_FStar.Pervasives.Native.Some_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@a (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x1)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@a))
  :named projection_inverse_FStar.Pervasives.Native.Some_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Some @u0 @x1 @x2)) @x2)
    :pattern ((FStar.Pervasives.Native.Some @u0 @x1 @x2))
    :qid projection_inverse_FStar.Pervasives.Native.Some_@v))
  :named projection_inverse_FStar.Pervasives.Native.Some_@v))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Native.Some @u1 @x2 @x3)
      (FStar.Pervasives.Native.option @u1 @x4))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x3
       (FStar.Pervasives.Native.Some @u1 @x2 @x3))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Native.Some @u1 @x2 @x3)
       (FStar.Pervasives.Native.option @u1 @x4)))
    :qid subterm_ordering_FStar.Pervasives.Native.Some))
  :named subterm_ordering_FStar.Pervasives.Native.Some))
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
; name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(31,5-31,11); use=FStar.Pervasives.Native.fst(31,5-31,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1)
     (FStar.Pervasives.Native.option @u0 @x1))
    :pattern ((ApplyTT (FStar.Pervasives.Native.option@tok @u0) @x1))
    :pattern ((FStar.Pervasives.Native.option @u0 @x1))
    :qid token_correspondence_FStar.Pervasives.Native.option@tok))
  :named token_correspondence_FStar.Pervasives.Native.option@tok))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_None; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(32,4-32,8); use=FStar.Pervasives.Native.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_None @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_None))
  :named typing_FStar.Pervasives.Native.uu___is_None))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.uu___is_Some; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Pervasives.Native.option @u0 @x1)))
     (HasType (FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Pervasives.Native.uu___is_Some @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.uu___is_Some))
  :named typing_FStar.Pervasives.Native.uu___is_Some))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_carrier; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16); use=Pulse.Lib.PCM.FractionalPreorder.fst(26,5-26,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_carrier))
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
(declare-fun uu___570 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_d5f8b507d773319a11d6db3094198932))
  :named @kick_partial_app_d5f8b507d773319a11d6db3094198932))







; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *)
;   (forall (x0: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;       (x1: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p).
;       (* - Could not prove post-condition *)
;       forall (k: Prims.pure_post Prims.prop).
;         (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;         ~(None? (x0, x1)._1._1 && None? (x0, x1)._2._1) /\
;         ~(Some? (x0, x1)._1._1 && None? (x0, x1)._2._1) /\
;         ~(None? (x0, x1)._1._1 && Some? (x0, x1)._2._1) /\
;         ~(Some? (x0, x1)._1._1 && Some? (x0, x1)._2._1) ==>
;         Prims.l_False) /\
;   (forall (x: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;       (y: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p).
;       (match x, y with
;         | (FStar.Pervasives.Native.None , t0), (FStar.Pervasives.Native.None , t1) ->
;           PulseCore.Preorder.extends t0 t1 \/ PulseCore.Preorder.extends t1 t0
;         | (FStar.Pervasives.Native.Some _, t0), (FStar.Pervasives.Native.None , t1) ->
;           PulseCore.Preorder.extends t0 t1
;         | (FStar.Pervasives.Native.None , t0), (FStar.Pervasives.Native.Some _, t1) ->
;           PulseCore.Preorder.extends t1 t0
;         | (FStar.Pervasives.Native.Some p0, t0), (FStar.Pervasives.Native.Some p1, t1) ->
;           t0 == t1 /\ p0 +. p1 <=. 1.0R) <==>
;       (match y, x with
;         | (FStar.Pervasives.Native.None , t0), (FStar.Pervasives.Native.None , t1) ->
;           PulseCore.Preorder.extends t0 t1 \/ PulseCore.Preorder.extends t1 t0
;         | (FStar.Pervasives.Native.Some _, t0), (FStar.Pervasives.Native.None , t1) ->
;           PulseCore.Preorder.extends t0 t1
;         | (FStar.Pervasives.Native.None , t0), (FStar.Pervasives.Native.Some _, t1) ->
;           PulseCore.Preorder.extends t1 t0
;         | (FStar.Pervasives.Native.Some p0, t0), (FStar.Pervasives.Native.Some p1, t1) ->
;           t0 == t1 /\ p0 +. p1 <=. 1.0R))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm_composable’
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
      (and (HasType @x0 (Tm_type uu___570)) (HasType @x1 (FStar.Preorder.preorder uu___570 @x0)))
      ;; def=FStar.PCM.fst(24,48-24,78); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
      (and
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(29,2-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(29,2-36,23)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___570 @x0 @x1))
           (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___570 @x0 @x1)))
          ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(29,2-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(29,2-36,23)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Prims.pure_post U_zero Prims.prop))
              ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
              (forall ((@x5 Term))
               (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
                (Valid
                 ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
                 (ApplyTT @x4 @x5))
                :pattern ((ApplyTT @x4 @x5))
                :qid @query.3))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,5-31,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,5-31,25)
              (not
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,5-31,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,5-31,25)
               (and
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_None
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3)))))
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_None
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3)))))))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(32,5-32,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(32,5-32,27)
              (not
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(32,5-32,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(32,5-32,27)
               (and
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3)))))
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_None
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3)))))))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(33,5-33,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(33,5-33,27)
              (not
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(33,5-33,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(33,5-33,27)
               (and
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_None
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3)))))
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3)))))))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(34,5-34,31); use=Pulse.Lib.PCM.FractionalPreorder.fst(34,5-34,31)
              (not
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(34,5-34,31); use=Pulse.Lib.PCM.FractionalPreorder.fst(34,5-34,31)
               (and
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3)))))
                (BoxBool_proj_0
                 (FStar.Pervasives.Native.uu___is_Some
                  U_zero
                  PulseCore.FractionalPermission.perm
                  (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                   U_zero
                   uu___570
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___570 @x0 @x1)
                   (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                    uu___570
                    uu___570
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.tuple2
                     U_zero
                     uu___570
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___570 @x0 @x1))
                    (FStar.Pervasives.Native.Mktuple2
                     uu___570
                     uu___570
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     (FStar.Pervasives.Native.tuple2
                      U_zero
                      uu___570
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___570 @x0 @x1))
                     @x2
                     @x3))))))))
             label_1)
            :qid @query.2)))
         :qid @query.1))
       ;; def=FStar.PCM.fst(24,48-24,78); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___570 @x0 @x1))
           (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___570 @x0 @x1)))
          ;; def=FStar.PCM.fst(24,61-24,77); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
          (or
           label_2
           ;; def=FStar.PCM.fst(24,61-24,77); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
           (iff
            (let
              ((@lb4
                (FStar.Pervasives.Native.Mktuple2
                 uu___570
                 uu___570
                 (FStar.Pervasives.Native.tuple2
                  U_zero
                  uu___570
                  (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                  (PulseCore.Preorder.hist uu___570 @x0 @x1))
                 (FStar.Pervasives.Native.tuple2
                  U_zero
                  uu___570
                  (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                  (PulseCore.Preorder.hist uu___570 @x0 @x1))
                 @x2
                 @x3)))
             (ite
              (and
               (is-FStar.Pervasives.Native.None
                (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
               (is-FStar.Pervasives.Native.None
                (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,64); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,64)
              (or
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                 (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                 (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))))
              (ite
               (and
                (is-FStar.Pervasives.Native.Some
                 (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                (is-FStar.Pervasives.Native.None
                 (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                 (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
               (ite
                (and
                 (is-FStar.Pervasives.Native.None
                  (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                 (is-FStar.Pervasives.Native.Some
                  (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47)
                (Valid
                 ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                   (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))))
                (ite
                 (and
                  (is-FStar.Pervasives.Native.Some
                   (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                  (is-FStar.Pervasives.Native.Some
                   (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
                 ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-36,23)
                 (and
                  ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-35,12); use=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-35,12)
                  (=
                   (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
                   (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                  ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23)
                  (Valid
                   ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23)
                   (FStar.Real.op_Less_Equals_Dot
                    (FStar.Real.op_Plus_Dot
                     (FStar.Pervasives.Native.Some_@v
                      (FStar.Pervasives.Native.Mktuple2_@_1
                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                     (FStar.Pervasives.Native.Some_@v
                      (FStar.Pervasives.Native.Mktuple2_@_1
                       (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
                    (BoxReal 1.0))))
                 Unreachable)))))
            (let
              ((@lb4
                (FStar.Pervasives.Native.Mktuple2
                 uu___570
                 uu___570
                 (FStar.Pervasives.Native.tuple2
                  U_zero
                  uu___570
                  (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                  (PulseCore.Preorder.hist uu___570 @x0 @x1))
                 (FStar.Pervasives.Native.tuple2
                  U_zero
                  uu___570
                  (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                  (PulseCore.Preorder.hist uu___570 @x0 @x1))
                 @x3
                 @x2)))
             (ite
              (and
               (is-FStar.Pervasives.Native.None
                (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
               (is-FStar.Pervasives.Native.None
                (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,64); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,64)
              (or
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,30-31,45)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                 (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64); use=Pulse.Lib.PCM.FractionalPreorder.fst(31,49-31,64)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                 (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))))
              (ite
               (and
                (is-FStar.Pervasives.Native.Some
                 (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                (is-FStar.Pervasives.Native.None
                 (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(32,32-32,47)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                 (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
               (ite
                (and
                 (is-FStar.Pervasives.Native.None
                  (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                 (is-FStar.Pervasives.Native.Some
                  (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47)
                (Valid
                 ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(33,32-33,47)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___570) @x0) @x1)
                   (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                  (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))))
                (ite
                 (and
                  (is-FStar.Pervasives.Native.Some
                   (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                  (is-FStar.Pervasives.Native.Some
                   (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
                 ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-36,23)
                 (and
                  ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-35,12); use=Pulse.Lib.PCM.FractionalPreorder.fst(35,4-35,12)
                  (=
                   (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
                   (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                  ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23)
                  (Valid
                   ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(36,4-36,23)
                   (FStar.Real.op_Less_Equals_Dot
                    (FStar.Real.op_Plus_Dot
                     (FStar.Pervasives.Native.Some_@v
                      (FStar.Pervasives.Native.Mktuple2_@_1
                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                     (FStar.Pervasives.Native.Some_@v
                      (FStar.Pervasives.Native.Mktuple2_@_1
                       (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
                    (BoxReal 1.0))))
                 Unreachable))))))))
         :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.pcm_composable, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_composable (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok (Universe) Term)
(declare-fun PulseCore.Preorder.p_composable (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.p_composable@tok (Universe) Term)
(declare-fun PulseCore.Preorder.p_op (Universe Term Term Term Term) Term)
(declare-fun PulseCore.Preorder.p_op@tok (Universe) Term)
(declare-fun Tm_abs_5fa10f0f276cff829eebea92291b7a59 (Universe Term Term) Term)
(declare-fun Tm_abs_c1c338e0740cd918cd4bf02eb9236389 (Universe Term Term) Term)
; q: FStar.Preorder.preorder a -> FStar.PCM.symrel (hist q)
(declare-fun Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 (Universe) Term)
; x0: pcm_carrier p -> x1: pcm_carrier p -> prop
(declare-fun Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 (Universe Term Term) Term)
; x: hist q -> y: hist q -> Prims.prop
(declare-fun Tm_arrow_bba605a74b44ed1489e475ecb5b72988 (Universe Term Term) Term)
; p: preorder a -> symrel (pcm_carrier p)
(declare-fun Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 (Universe) Term)
; q: FStar.Preorder.preorder a -> x: hist q -> y: hist q {p_composable q x y} -> hist q
(declare-fun Tm_arrow_fd48b904c968fa832ef16b8201dd2eff (Universe) Term)
(declare-fun Tm_refine_95c018dbf2a934ae24ad8c45f939a0e1 (Universe Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_02092acddda2ddc7d13adc67bab673ba))
  :named @kick_partial_app_02092acddda2ddc7d13adc67bab673ba))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_extends; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_47ffb6d36241979fc64bc32142a5c79f))
  :named @kick_partial_app_47ffb6d36241979fc64bc32142a5c79f))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op_nil; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_62afeb7c1dfadf5ac7eb2857272bd163))
  :named @kick_partial_app_62afeb7c1dfadf5ac7eb2857272bd163))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.p_op@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Preorder.p_op @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_95f5ea4cb3d4cd2303b0aa056913e23c))
  :named @kick_partial_app_95f5ea4cb3d4cd2303b0aa056913e23c))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.history_composable; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_99d7195c6409758b4a1f1412fe91c303))
  :named @kick_partial_app_99d7195c6409758b4a1f1412fe91c303))
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_e6dff020e9b7e794d34f1129df60373f))
  :named @kick_partial_app_e6dff020e9b7e794d34f1129df60373f))
; interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
          (HasType @x5 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x4) @x5))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
         (IsTotFun (ApplyTT @x0 @x4)))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u1 @x2 @x3)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
; interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u1))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.symrel @u1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u1)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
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
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_composable
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
     (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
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
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0)
     (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u0))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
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
; interpretation_Tm_abs_c1c338e0740cd918cd4bf02eb9236389
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u2 @x3 @x4) @x0) @x1)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u2
          @u2
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u2
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u2 @x3 @x4))
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u2
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u2 @x3 @x4))
          @x0
          @x1)))
      (ite
       (and
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (Prims.l_or
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))))
       (ite
        (and
         (is-FStar.Pervasives.Native.Some
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (is-FStar.Pervasives.Native.None
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
        (ite
         (and
          (is-FStar.Pervasives.Native.None
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          (is-FStar.Pervasives.Native.Some
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u2) @x3) @x4)
           (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
          (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (ite
          (and
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
          (Prims.l_and
           (Prims.eq2
            @u2
            (PulseCore.Preorder.hist @u2 @x3 @x4)
            (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
            (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))
           (FStar.Real.op_Less_Equals_Dot
            (FStar.Real.op_Plus_Dot
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
            (BoxReal 1.0)))
          Tm_unit))))))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
  :named interpretation_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
; kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,22-126,64); use=PulseCore.Preorder.fst(126,22-126,64)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_8d384c1f201d4e3900b33303cc801bc8 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
  :named kinding_Tm_arrow_8d384c1f201d4e3900b33303cc801bc8))
; kinding_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,53-28,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
  :named kinding_Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83))
; kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988
;;; Fact-ids: Name PulseCore.Preorder.p_composable; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(126,56-126,64); use=PulseCore.Preorder.fst(126,56-126,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_bba605a74b44ed1489e475ecb5b72988 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
  :named kinding_Tm_arrow_bba605a74b44ed1489e475ecb5b72988))
; kinding_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,23-28,68)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
  :named kinding_Tm_arrow_d4dd88ea88d40819b7d2372f295e80b5))
; kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff
;;; Fact-ids: Name PulseCore.Preorder.p_op; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(130,14-130,89); use=PulseCore.Preorder.fst(130,14-130,89)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_fd48b904c968fa832ef16b8201dd2eff @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
  :named kinding_Tm_arrow_fd48b904c968fa832ef16b8201dd2eff))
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
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2)
       (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
      :pattern
       ((ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2))
      :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
      :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_composable.1))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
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
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(28,4-28,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
      (FStar.PCM.symrel @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_composable))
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
; typing_Tm_abs_c1c338e0740cd918cd4bf02eb9236389
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_composable; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(30,2-36,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u0 @x1 @x2)
     (Tm_arrow_a624a20dfaf98ee82ff56fd21d75cd83 @u0 @x1 @x2))
    :pattern ((Tm_abs_c1c338e0740cd918cd4bf02eb9236389 @u0 @x1 @x2))
    :qid typing_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
  :named typing_Tm_abs_c1c338e0740cd918cd4bf02eb9236389))
(push) ;; push{1
; universe local constant
(declare-fun uu___565 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid @kick_partial_app_9f5bbedf6b7c5bc110a3eb5c1cc54d7d))
  :named @kick_partial_app_9f5bbedf6b7c5bc110a3eb5c1cc54d7d))
(declare-fun Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named refinement_kinding_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41)
      (Valid
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named refinement_interpretation_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
; haseq for Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named haseqTm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_b7d7d41e33e3461a09b83a55d457f972))
  :named @kick_partial_app_b7d7d41e33e3461a09b83a55d457f972))
; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (x: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;   (y:
;   Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p
;     {Pulse.Lib.PCM.FractionalPreorder.pcm_composable p x y}).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)).
;     (forall (x: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p). {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(None? (x, y)._1._1 && None? (x, y)._2._1) /\ ~(Some? (x, y)._1._1 && None? (x, y)._2._1) /\
;       ~(None? (x, y)._1._1 && Some? (x, y)._2._1) /\ ~(Some? (x, y)._1._1 && Some? (x, y)._2._1) ==>
;       Prims.l_False) /\
;     (forall (b: PulseCore.Preorder.hist p) (b: PulseCore.Preorder.hist p).
;         (x, y) == ((FStar.Pervasives.Native.None, b), (FStar.Pervasives.Native.None, b)) ==>
;         PulseCore.Preorder.p_composable p b b) /\
;     (~(None? (x, y)._1._1 && None? (x, y)._2._1) ==>
;       ~(Some? (x, y)._1._1 && None? (x, y)._2._1) ==>
;       ~(None? (x, y)._1._1 && Some? (x, y)._2._1) ==>
;       (forall (b: PulseCore.FractionalPermission.perm)
;           (b: PulseCore.Preorder.hist p)
;           (b: PulseCore.FractionalPermission.perm)
;           (b: PulseCore.Preorder.hist p).
;           (x, y) == ((FStar.Pervasives.Native.Some b, b), (FStar.Pervasives.Native.Some b, b)) ==>
;           b +. b >. 0.0R))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm_op’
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
       (HasType @x0 (Tm_type uu___565))
       (HasType @x1 (FStar.Preorder.preorder uu___565 @x0))
       (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___565 @x0 @x1))
       (HasType @x3 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 uu___565 @x0 @x1 @x2)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType
           @x4
           (Prims.pure_post uu___565 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___565 @x0 @x1)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
          (forall ((@x5 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
             (ApplyTT @x4 @x5))
            :pattern ((ApplyTT @x4 @x5))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
         (and
          (implies
           ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-47,31); use=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-47,31)
           (and
            ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-44,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-44,25)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-44,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-44,25)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))))
            ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(45,5-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(45,5-45,25)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(45,5-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(45,5-45,25)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))))
            ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(46,5-46,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(46,5-46,25)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(46,5-46,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(46,5-46,25)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))))
            ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(47,5-47,31); use=Pulse.Lib.PCM.FractionalPreorder.fst(47,5-47,31)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(47,5-47,31); use=Pulse.Lib.PCM.FractionalPreorder.fst(47,5-47,31)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3))))))))
           label_1)
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
          (forall ((@x5 Term))
           (! (implies
             (HasType @x5 (PulseCore.Preorder.hist uu___565 @x0 @x1))
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (PulseCore.Preorder.hist uu___565 @x0 @x1))
                 ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(43,8-44,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,8-44,26)
                 (=
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1)
                    (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                    @x5)
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1)
                    (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                    @x6))))
                ;; def=PulseCore.Preorder.fst(130,60-130,78); use=Pulse.Lib.PCM.FractionalPreorder.fst(44,46-44,48)
                (or
                 label_2
                 ;; def=PulseCore.Preorder.fst(130,60-130,78); use=Pulse.Lib.PCM.FractionalPreorder.fst(44,46-44,48)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(130,60-130,78); use=Pulse.Lib.PCM.FractionalPreorder.fst(44,46-44,48)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok uu___565) @x0) @x1)
                    @x5)
                   @x6))))
               :qid @query.4)))
            :qid @query.3))
          (implies
           ;; def=Prims.fst(355,18-355,39); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
           (and
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-44,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(44,5-44,25)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))))
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(45,5-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(45,5-45,25)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))))
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(46,5-46,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(46,5-46,25)
             (and
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_None
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3)))))
              (BoxBool_proj_0
               (FStar.Pervasives.Native.uu___is_Some
                U_zero
                PulseCore.FractionalPermission.perm
                (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                 U_zero
                 uu___565
                 (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                 (PulseCore.Preorder.hist uu___565 @x0 @x1)
                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                  uu___565
                  uu___565
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.tuple2
                   U_zero
                   uu___565
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___565 @x0 @x1))
                  (FStar.Pervasives.Native.Mktuple2
                   uu___565
                   uu___565
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___565
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___565 @x0 @x1))
                   @x2
                   @x3))))))))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 PulseCore.FractionalPermission.perm)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (PulseCore.Preorder.hist uu___565 @x0 @x1))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 PulseCore.FractionalPermission.perm)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,2-47,55)
                    (forall ((@x8 Term))
                     (! (implies
                       (and
                        (HasType @x8 (PulseCore.Preorder.hist uu___565 @x0 @x1))
                        ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(43,8-47,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(43,8-47,32)
                        (=
                         (FStar.Pervasives.Native.Mktuple2
                          uu___565
                          uu___565
                          (FStar.Pervasives.Native.tuple2
                           U_zero
                           uu___565
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___565 @x0 @x1))
                          (FStar.Pervasives.Native.tuple2
                           U_zero
                           uu___565
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___565 @x0 @x1))
                          @x2
                          @x3)
                         (FStar.Pervasives.Native.Mktuple2
                          uu___565
                          uu___565
                          (FStar.Pervasives.Native.tuple2
                           U_zero
                           uu___565
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___565 @x0 @x1))
                          (FStar.Pervasives.Native.tuple2
                           U_zero
                           uu___565
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___565 @x0 @x1))
                          (FStar.Pervasives.Native.Mktuple2
                           U_zero
                           uu___565
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___565 @x0 @x1)
                           (FStar.Pervasives.Native.Some
                            U_zero
                            PulseCore.FractionalPermission.perm
                            @x5)
                           @x6)
                          (FStar.Pervasives.Native.Mktuple2
                           U_zero
                           uu___565
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___565 @x0 @x1)
                           (FStar.Pervasives.Native.Some
                            U_zero
                            PulseCore.FractionalPermission.perm
                            @x7)
                           @x8))))
                       ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.PCM.FractionalPreorder.fst(47,41-47,51)
                       (or
                        label_3
                        ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.PCM.FractionalPreorder.fst(47,41-47,51)
                        (Valid
                         ;; def=PulseCore.FractionalPermission.fst(34,29-34,38); use=Pulse.Lib.PCM.FractionalPreorder.fst(47,41-47,51)
                         (FStar.Real.op_Greater_Dot (FStar.Real.op_Plus_Dot @x5 @x7) (BoxReal 0.0)))))
                      :qid @query.8)))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5)))))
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.pcm_op, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___33 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *) PulseCore.Preorder.qhistory p []
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm_one’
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
      (and (HasType @x0 (Tm_type uu___33)) (HasType @x1 (FStar.Preorder.preorder uu___33 @x0)))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(49,61-49,63)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(49,55-49,59)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(49,55-49,59)
        (PulseCore.Preorder.qhistory uu___33 @x0 @x1 (Prims.Nil uu___33 @x0)))))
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.pcm_one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.PCM.Mkpcm_ (Universe Term Term Term Term) Term)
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
(declare-fun FStar.PCM.__proj__Mkpcm___item__op (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm___item__op@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_one (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_op (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok (Universe) Term)
; p: preorder a -> x: pcm_carrier p -> y: pcm_carrier p {pcm_composable p x y} -> pcm_carrier p
(declare-fun Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 (Universe) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 (Universe Term Term Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name PulseCore.Preorder.pcm_of_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_1c2998d68b8f34c2633cb513e0fbe1eb))
  :named @kick_partial_app_1c2998d68b8f34c2633cb513e0fbe1eb))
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
;;; Fact-ids: Name PulseCore.Preorder.pcm_history; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_41fa6f71109dac2744b94f883c16b6b6))
  :named @kick_partial_app_41fa6f71109dac2744b94f883c16b6b6))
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
;;; Fact-ids: Name PulseCore.Preorder.pcm_of_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_78f0e864992f0b123370bd9fe2df3a0d))
  :named @kick_partial_app_78f0e864992f0b123370bd9fe2df3a0d))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm'; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_cea4d9b7e54ebebde5b86ecd42a3ec27))
  :named @kick_partial_app_cea4d9b7e54ebebde5b86ecd42a3ec27))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid @kick_partial_app_fc205de94c8f543dd0d3057a32a762b9))
  :named @kick_partial_app_fc205de94c8f543dd0d3057a32a762b9))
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
; interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u1))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.2))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.3))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u1)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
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
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 106 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
    :pattern ((FStar.PCM.pcm_ @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm_))
  :named constructor_distinct_FStar.PCM.pcm_))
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
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_pcm'
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm'; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2)
     (FStar.PCM.Mkpcm_
      @u0
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
      (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_one
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_one; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2)
     (FStar.Pervasives.Native.Mktuple2
      U_zero
      @u0
      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
      (PulseCore.Preorder.hist @u0 @x1 @x2)
      (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
      (Prims.Nil @u0 @x1)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
; Equation for Pulse.Lib.PCM.FractionalPreorder.pcm_op
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4)
     (let
       ((@lb5
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u0
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u0 @x1 @x2))
          (FStar.Pervasives.Native.tuple2
           U_zero
           @u0
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u0 @x1 @x2))
          @x3
          @x4)))
      (ite
       (and
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
        (is-FStar.Pervasives.Native.None
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        @u0
        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.hist @u0 @x1 @x2)
        (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
        (PulseCore.Preorder.p_op
         @u0
         @x1
         @x2
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
       (ite
        (and
         (is-FStar.Pervasives.Native.Some
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
         (is-FStar.Pervasives.Native.None
          (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
        @x3
        (ite
         (and
          (is-FStar.Pervasives.Native.None
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          (is-FStar.Pervasives.Native.Some
           (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
         @x4
         (ite
          (and
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
           (is-FStar.Pervasives.Native.Some
            (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5))))
          (FStar.Pervasives.Native.Mktuple2
           U_zero
           @u0
           (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
           (PulseCore.Preorder.hist @u0 @x1 @x2)
           (FStar.Pervasives.Native.Some
            U_zero
            PulseCore.FractionalPermission.perm
            (FStar.Real.op_Plus_Dot
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
             (FStar.Pervasives.Native.Some_@v
              (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb5)))))
           (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb5)))
          Tm_unit))))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 107 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
    :pattern ((FStar.PCM.pcm_@tok @u0))
    :qid fresh_token_FStar.PCM.pcm_@tok))
  :named fresh_token_FStar.PCM.pcm_@tok))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0)
     (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u0))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0))
    :qid function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named function_token_typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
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
; haseq for Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named haseqTm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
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
; kinding_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,15-41,17)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_a156be3f8e19cf57bf16fc6fba703653 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
  :named kinding_Tm_arrow_a156be3f8e19cf57bf16fc6fba703653))
; kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-30,32); use=FStar.PCM.fst(28,5-30,32)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_b3fac581c29dc335883c32c911e60a35 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
  :named kinding_Tm_arrow_b3fac581c29dc335883c32c911e60a35))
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
; kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,11-30,32); use=FStar.PCM.fst(30,8-30,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e1534e83cb62e69f328ebb02235e963c @x0 @u1 @x2) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
  :named kinding_Tm_arrow_e1534e83cb62e69f328ebb02235e963c))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,2-30,4); use=FStar.PCM.fst(30,2-30,4)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2) (FStar.PCM.Mkpcm__@op @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@op))
  :named proj_equation_FStar.PCM.Mkpcm__@op))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41)
      (Valid
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,21-40,41)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u2) @x3) @x4)
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named refinement_interpretation_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
  :named refinement_kinding_Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(40,2-40,44)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
  :named refinement_kinding_Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2) @x3)
        @x4)
       (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_op.1))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op@tok @u0))
    :qid token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named token_correspondence_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm'; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(51,4-51,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2)
      (FStar.PCM.pcm_ @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm_))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_one; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(49,4-49,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_one @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_one))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.pcm_op; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_b9ae8b851b90ee40a45e94e0e2c05f18 @u0 @x1 @x2 @x3)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_op @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.pcm_op))
(push) ;; push{1
; universe local constant
(declare-fun uu___34 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_3c837142b0253bec31ee342d2cc3f791))
  :named @kick_partial_app_3c837142b0253bec31ee342d2cc3f791))
(declare-fun Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b))
  :named refinement_kinding_Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u2 @x3 @x4))
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b))
  :named refinement_interpretation_Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b))
; haseq for Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b))
  :named haseqTm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_d7ea2b4e68206406c98369afd4f8ed7d))
  :named @kick_partial_app_d7ea2b4e68206406c98369afd4f8ed7d))

; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *)
;   forall (_: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;     (_:
;     y:
;     Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p
;       {(Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable _ y}).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _ _ ==
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _ _ ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fp_lem_commutative’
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
      (and (HasType @x0 (Tm_type uu___34)) (HasType @x1 (FStar.Preorder.preorder uu___34 @x0)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___34 @x0 @x1))
          (HasType @x3 (Tm_refine_f7133c7de3e442adfddc6b7bb4d5cd0b uu___34 @x0 @x1 @x2)))
         ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
             (forall ((@x5 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x5 Prims.unit))
                 ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
                 (or
                  label_2
                  ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___34)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___34 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___34 @x0 @x1))
                     @x2)
                    @x3)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___34)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___34 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___34 @x0 @x1))
                     @x3)
                    @x2))))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
                 (ApplyTT @x4 @x5)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
                  (ApplyTT @x4 @x5)))
               :qid @query.3)))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,2-58,15)
                (ApplyTT @x4 @x5)))
              :qid @query.4)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_04d68d31cbd4d3435c0ae80c3a9a1d41))
  :named @kick_partial_app_04d68d31cbd4d3435c0ae80c3a9a1d41))
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_460380ad84179ee9485ca8dfab275234))
  :named @kick_partial_app_460380ad84179ee9485ca8dfab275234))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_d9447461f6e2d0902ccc43e7c44521ae))
  :named @kick_partial_app_d9447461f6e2d0902ccc43e7c44521ae))

(declare-fun Tm_refine_b5db774750eeeb25cd328573a3cedcd3 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b5db774750eeeb25cd328573a3cedcd3))
  :named refinement_kinding_Tm_refine_b5db774750eeeb25cd328573a3cedcd3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u2 @x3 @x4))
         @x5)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u2 @x3 @x4))
         @x6)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm___item__op@tok @u2)
            (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u2 @x3 @x4))
          @x5)
         @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_b5db774750eeeb25cd328573a3cedcd3))
  :named refinement_interpretation_Tm_refine_b5db774750eeeb25cd328573a3cedcd3))
; haseq for Tm_refine_b5db774750eeeb25cd328573a3cedcd3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_b5db774750eeeb25cd328573a3cedcd3))
  :named haseqTm_refine_b5db774750eeeb25cd328573a3cedcd3))







; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *)
;   forall (_: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;     (_: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;     (_:
;     z:
;     Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p
;       { (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable _ z /\
;         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable _
;           ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _ z) }).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable _ _ /\
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm'
;                   p)
;                 .op _
;                 _)
;             _ /\
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _
;             ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _ _) ==
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm'
;                   p)
;                 .op _
;                 _)
;             _ ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fp_lem_assoc_l’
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
      (and (HasType @x0 (Tm_type uu___36)) (HasType @x1 (FStar.Preorder.preorder uu___36 @x0)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x4 (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 uu___36 @x0 @x1 @x3 @x2)))
         ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x6 Prims.unit))
                 ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (or
                  label_2
                  ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (Valid
                   ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    @x3)))
                 ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (or
                  label_3
                  ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (Valid
                   ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                       @x2)
                      @x3))
                    @x4)))
                 ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (or
                  label_4
                  ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                      @x3)
                     @x4))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                       @x2)
                      @x3))
                    @x4))))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (ApplyTT @x5 @x6)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (ApplyTT @x5 @x6)))
               :qid @query.3)))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
                (ApplyTT @x5 @x6)))
              :qid @query.4)))
           :qid @query.2)))
        :qid @query.1)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type uu___36)) (HasType @x1 (FStar.Preorder.preorder uu___36 @x0)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x4 (Tm_refine_b5db774750eeeb25cd328573a3cedcd3 uu___36 @x0 @x1 @x3 @x2)))
         ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x6 Prims.unit))
                 ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (or
                  label_2
                  ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (Valid
                   ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    @x3)))
                 ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (or
                  label_3
                  ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (Valid
                   ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                       @x2)
                      @x3))
                    @x4)))
                 ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (or
                  label_4
                  ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                      @x3)
                     @x4))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                       @x2)
                      @x3))
                    @x4))))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (ApplyTT @x5 @x6)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
                  (ApplyTT @x5 @x6)))
               :qid @query.3)))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,2-62,17)
                (ApplyTT @x5 @x6)))
              :qid @query.4)))
           :qid @query.2)))
        :qid @query.1)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_4690cdec1035f1f78f56f6cdfd7ec20d))
  :named @kick_partial_app_4690cdec1035f1f78f56f6cdfd7ec20d))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_814e4aa425455491cda422974ce48f90))
  :named @kick_partial_app_814e4aa425455491cda422974ce48f90))
(push) ;; push{1
; universe local constant
(declare-fun uu___36 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_460380ad84179ee9485ca8dfab275234))
  :named @kick_partial_app_460380ad84179ee9485ca8dfab275234))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_d9447461f6e2d0902ccc43e7c44521ae))
  :named @kick_partial_app_d9447461f6e2d0902ccc43e7c44521ae))

(declare-fun Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_46ad67334ef5cb57d16e8289ff1eba14))
  :named refinement_kinding_Tm_refine_46ad67334ef5cb57d16e8289ff1eba14))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u2 @x3 @x4))
         @x5)
        @x6))
      ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2)
           (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u2 @x3 @x4))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.PCM.__proj__Mkpcm___item__op@tok @u2)
             (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
            (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u2 @x3 @x4))
           @x5)
          @x6))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_46ad67334ef5cb57d16e8289ff1eba14))
  :named refinement_interpretation_Tm_refine_46ad67334ef5cb57d16e8289ff1eba14))
; haseq for Tm_refine_46ad67334ef5cb57d16e8289ff1eba14
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_46ad67334ef5cb57d16e8289ff1eba14))
  :named haseqTm_refine_46ad67334ef5cb57d16e8289ff1eba14))







; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *)
;   forall (_: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;     (_: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p)
;     (_:
;     z:
;     Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p
;       { (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable _ _ /\
;         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm'
;                 p)
;               .op _
;               _)
;           z }).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable _ _ /\
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable _
;             ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _ _) /\
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _
;             ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op _ _) ==
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm'
;                   p)
;                 .op _
;                 _)
;             _ ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fp_lem_assoc_r’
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
      (and (HasType @x0 (Tm_type uu___36)) (HasType @x1 (FStar.Preorder.preorder uu___36 @x0)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x4 (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 uu___36 @x0 @x1 @x2 @x3)))
         ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x6 Prims.unit))
                 ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (or
                  label_2
                  ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (Valid
                   ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x3)
                    @x4)))
                 ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (or
                  label_3
                  ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (Valid
                   ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                      @x3)
                     @x4))))
                 ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (or
                  label_4
                  ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                      @x3)
                     @x4))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                       @x2)
                      @x3))
                    @x4))))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (ApplyTT @x5 @x6)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (ApplyTT @x5 @x6)))
               :qid @query.3)))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
                (ApplyTT @x5 @x6)))
              :qid @query.4)))
           :qid @query.2)))
        :qid @query.1)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type uu___36)) (HasType @x1 (FStar.Preorder.preorder uu___36 @x0)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
          (HasType @x4 (Tm_refine_46ad67334ef5cb57d16e8289ff1eba14 uu___36 @x0 @x1 @x2 @x3)))
         ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x6 Prims.unit))
                 ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (or
                  label_2
                  ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (Valid
                   ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x3)
                    @x4)))
                 ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (or
                  label_3
                  ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (Valid
                   ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                      @x3)
                     @x4))))
                 ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (or
                  label_4
                  ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     @x2)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                      @x3)
                     @x4))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT
                         (FStar.PCM.__proj__Mkpcm___item__op@tok uu___36)
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___36 @x0 @x1))
                        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___36 @x0 @x1))
                       @x2)
                      @x3))
                    @x4))))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (ApplyTT @x5 @x6)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
                  (ApplyTT @x5 @x6)))
               :qid @query.3)))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
            (forall ((@x6 Term))
             (! (implies
               (HasType @x6 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,2-65,17)
                (ApplyTT @x5 @x6)))
              :qid @query.4)))
           :qid @query.2)))
        :qid @query.1)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; free var typing
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (Prims.uu___is_Nil @u0 @x1 @x2) Prims.bool))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid typing_Prims.uu___is_Nil))
  :named typing_Prims.uu___is_Nil))
(push) ;; push{1
; universe local constant
(declare-fun uu___309 () Universe)
; a : Type (Type)
(declare-fun x_d831c5ace7727e0a48b8e0b0895eae67_1 () Term)
; binder_x_d831c5ace7727e0a48b8e0b0895eae67_1
;;; Fact-ids: 
(assert
 (! (HasType x_d831c5ace7727e0a48b8e0b0895eae67_1 (Tm_type uu___309))
  :named binder_x_d831c5ace7727e0a48b8e0b0895eae67_1))
; p : FStar.Preorder.preorder a (FStar.Preorder.preorder a)
(declare-fun x_3d727984e8445e8df516053fe2b11929_2 () Term)
; binder_x_3d727984e8445e8df516053fe2b11929_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_3d727984e8445e8df516053fe2b11929_2
   (FStar.Preorder.preorder uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1))
  :named binder_x_3d727984e8445e8df516053fe2b11929_2))
; l : PulseCore.Preorder.hist p (PulseCore.Preorder.hist p)
(declare-fun x_eff853d30e8bc173c010feb3947ed83a_3 () Term)
; binder_x_eff853d30e8bc173c010feb3947ed83a_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_eff853d30e8bc173c010feb3947ed83a_3
   (PulseCore.Preorder.hist
    uu___309
    x_d831c5ace7727e0a48b8e0b0895eae67_1
    x_3d727984e8445e8df516053fe2b11929_2))
  :named binder_x_eff853d30e8bc173c010feb3947ed83a_3))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.PCM.FractionalPreorder.extends_nil (Universe Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.PCM.FractionalPreorder.extends_nil@tok (Universe) Term)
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
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,4-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_163496dd00b6f4ee71a83cb0a5a7c033))
  :named @kick_partial_app_163496dd00b6f4ee71a83cb0a5a7c033))

; Encoding query formula : (forall (_: Prims.squash Prims.l_True).
;     (* - Could not prove post-condition *) PulseCore.Preorder.qhistory p []) /\
; (forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit). PulseCore.Preorder.extends l [] ==> p pure_result) ==>
;     (forall (k: Prims.pure_post Prims.unit).
;         (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;         (~(Nil? l) /\ ~(Cons? l) ==> Prims.l_False) /\
;         (l == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;         (~(Nil? l) ==>
;           (forall (b: a) (b: Prims.list a).
;               l == b :: b ==>
;               PulseCore.Preorder.qhistory p b /\ (p << p \/ b << l) /\
;               (forall (any_result: Prims.list a).
;                   b == any_result ==>
;                   (forall (pure_result: Prims.unit).
;                       PulseCore.Preorder.extends b [] ==> k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec extends_nil’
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
   ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
   (and
    ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
    (forall ((@x0 Term))
     (! (implies
       (HasType @x0 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(69,23-69,25)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
        (Valid
         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
         (PulseCore.Preorder.qhistory
          uu___309
          x_d831c5ace7727e0a48b8e0b0895eae67_1
          x_3d727984e8445e8df516053fe2b11929_2
          (Prims.Nil uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1)))))
      :qid @query))
    ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero Prims.unit))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
        (forall ((@x1 Term))
         (! (implies
           (and
            (or label_2 (HasType @x1 Prims.unit))
            ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,10-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
            (or
             label_3
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,10-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
             (Valid
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,10-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (PulseCore.Preorder.extends@tok uu___309)
                  x_d831c5ace7727e0a48b8e0b0895eae67_1)
                 x_3d727984e8445e8df516053fe2b11929_2)
                x_eff853d30e8bc173c010feb3947ed83a_3)
               (Prims.Nil uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1)))))
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
            (ApplyTT @x0 @x1)))
          :pattern
           (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
             (ApplyTT @x0 @x1)))
          :qid @query.2)))
       ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
           (forall ((@x2 Term))
            (! (implies
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
              (Valid
               ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
               (ApplyTT @x0 @x2))
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
              (Valid
               ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
               (ApplyTT @x1 @x2)))
             :weight 0
             :pattern ((ApplyTT @x1 @x2))
             :qid @query.4)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
          (and
           (implies
            ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-68,48); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-71,9)
            (and
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-68,48); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-71,9)
             (not
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-68,48); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-71,9)
              (BoxBool_proj_0
               (Prims.uu___is_Nil
                uu___309
                x_d831c5ace7727e0a48b8e0b0895eae67_1
                x_eff853d30e8bc173c010feb3947ed83a_3)))
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-68,48); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-71,9)
             (not
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-68,48); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-71,9)
              (BoxBool_proj_0
               (Prims.uu___is_Cons
                uu___309
                x_d831c5ace7727e0a48b8e0b0895eae67_1
                x_eff853d30e8bc173c010feb3947ed83a_3))))
            label_4)
           (implies
            ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-72,6); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-72,6)
            (=
             x_eff853d30e8bc173c010feb3947ed83a_3
             (Prims.Nil uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1))
            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 Prims.unit)
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
               (Valid
                ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
                (ApplyTT @x1 @x2)))
              :qid @query.5)))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
            (not
             ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-68,48); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-71,9)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___309
               x_d831c5ace7727e0a48b8e0b0895eae67_1
               x_eff853d30e8bc173c010feb3947ed83a_3)))
            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
            (forall ((@x2 Term))
             (! (implies
               (HasType @x2 x_d831c5ace7727e0a48b8e0b0895eae67_1)
               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
               (forall ((@x3 Term))
                (! (implies
                  (and
                   (HasType @x3 (Prims.list uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1))
                   ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-73,9); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,8-73,9)
                   (=
                    x_eff853d30e8bc173c010feb3947ed83a_3
                    (Prims.Cons uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1 @x2 @x3)))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
                  (and
                   ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                   (or
                    label_5
                    ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                    (Valid
                     ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                     (PulseCore.Preorder.qhistory
                      uu___309
                      x_d831c5ace7727e0a48b8e0b0895eae67_1
                      x_3d727984e8445e8df516053fe2b11929_2
                      @x3)))
                   ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                   (or
                    label_6
                    ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                    (Valid
                     ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                     (Prims.precedes
                      uu___309
                      uu___309
                      (FStar.Preorder.preorder uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1)
                      (FStar.Preorder.preorder uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1)
                      x_3d727984e8445e8df516053fe2b11929_2
                      x_3d727984e8445e8df516053fe2b11929_2))
                    ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                    (Valid
                     ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,31-73,33)
                     (Prims.precedes
                      uu___309
                      uu___309
                      (PulseCore.Preorder.hist
                       uu___309
                       x_d831c5ace7727e0a48b8e0b0895eae67_1
                       x_3d727984e8445e8df516053fe2b11929_2)
                      (PulseCore.Preorder.hist
                       uu___309
                       x_d831c5ace7727e0a48b8e0b0895eae67_1
                       x_3d727984e8445e8df516053fe2b11929_2)
                      @x3
                      x_eff853d30e8bc173c010feb3947ed83a_3)))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1))
                       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,47-73,9); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
                       (= @x3 @x4))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,13-73,24)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Prims.unit)
                          ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,10-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,13-73,24)
                          (Valid
                           ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,10-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,13-73,24)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (PulseCore.Preorder.extends@tok uu___309)
                               x_d831c5ace7727e0a48b8e0b0895eae67_1)
                              x_3d727984e8445e8df516053fe2b11929_2)
                             @x3)
                            (Prims.Nil uu___309 x_d831c5ace7727e0a48b8e0b0895eae67_1))))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,13-73,24)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(73,13-73,24)
                          (ApplyTT @x1 @x5)))
                        :qid @query.9)))
                     :qid @query.8))))
                 :qid @query.7)))
              :qid @query.6)))))
         :qid @query.3)))
      :qid @query.1))))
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.extends_nil, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4)
     (Prims.l_and (Prims.eq2 (U_succ @u0) (Tm_type @u0) @x1 @x2) (Prims.eq2 @u0 @x1 @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Prims.op_Equals_Equals_Equals))
  :named defn_equation_Prims.op_Equals_Equals_Equals))
; Equation for Prims.op_Equals_Equals_Equals
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
     ;; def=Prims.fst(466,49-466,65); use=Prims.fst(466,49-466,65)
     (and
      ;; def=Prims.fst(466,49-466,55); use=Prims.fst(466,49-466,55)
      (= @x1 @x2)
      ;; def=Prims.fst(466,59-466,65); use=Prims.fst(466,59-466,65)
      (= @x3 @x4)))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid equation_Prims.op_Equals_Equals_Equals))
  :named equation_Prims.op_Equals_Equals_Equals))
; free var typing
;;; Fact-ids: Name Prims.op_Equals_Equals_Equals; Namespace Prims
(assert
 (! ;; def=Prims.fst(466,6-466,9); use=Prims.fst(466,6-466,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 @x1)
      (HasType @x4 @x2))
     (HasType (Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((Prims.op_Equals_Equals_Equals @u0 @x1 @x2 @x3 @x4))
    :qid typing_Prims.op_Equals_Equals_Equals))
  :named typing_Prims.op_Equals_Equals_Equals))
(push) ;; push{1
; universe local constant
(declare-fun uu___309 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_f0e4524e708832f8be8a7062c11b2820 (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_f0e4524e708832f8be8a7062c11b2820 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_f0e4524e708832f8be8a7062c11b2820 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f0e4524e708832f8be8a7062c11b2820))
  :named refinement_kinding_Tm_refine_f0e4524e708832f8be8a7062c11b2820))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f0e4524e708832f8be8a7062c11b2820 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist @u2 @x3 @x5))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33)
      (or
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
       (Valid
        ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
        (Prims.precedes
         @u2
         @u2
         (FStar.Preorder.preorder @u2 @x3)
         (FStar.Preorder.preorder @u2 @x4)
         @x5
         @x6))
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33)
       (and
        ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-68,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-68,33)
        (Valid
         ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-68,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-68,33)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Preorder.preorder @u2 @x3)
          (FStar.Preorder.preorder @u2 @x4)
          @x5
          @x6))
        ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
        (Valid
         ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(71,2-73,33)
         (Prims.precedes
          @u2
          @u2
          (PulseCore.Preorder.hist @u2 @x3 @x5)
          (PulseCore.Preorder.hist @u2 @x4 @x6)
          @x1
          @x7))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_f0e4524e708832f8be8a7062c11b2820 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_f0e4524e708832f8be8a7062c11b2820))
  :named refinement_interpretation_Tm_refine_f0e4524e708832f8be8a7062c11b2820))
; haseq for Tm_refine_f0e4524e708832f8be8a7062c11b2820
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,32-73,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f0e4524e708832f8be8a7062c11b2820 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.hist @u0 @x1 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f0e4524e708832f8be8a7062c11b2820 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_f0e4524e708832f8be8a7062c11b2820))
  :named haseqTm_refine_f0e4524e708832f8be8a7062c11b2820))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,4-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(69,4-69,9)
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
;   (l: PulseCore.Preorder.hist p)
;   (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (l: PulseCore.Preorder.hist p {p << p \/ p === p /\ l << l})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *) PulseCore.Preorder.qhistory p []
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec extends_nil’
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
   ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(68,0-73,33); use=Pulse.Lib.PCM.FractionalPreorder.fst(68,0-73,33)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___309))
       (HasType @x1 (FStar.Preorder.preorder uu___309 @x0))
       (HasType @x2 (PulseCore.Preorder.hist uu___309 @x0 @x1))
       (HasType @x3 (Tm_type uu___309))
       (HasType @x4 (FStar.Preorder.preorder uu___309 @x3))
       (HasType @x5 (Tm_refine_f0e4524e708832f8be8a7062c11b2820 uu___309 @x3 @x0 @x4 @x1 @x2))
       (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(69,23-69,25)
      (or
       label_1
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(69,23-69,25)
       (Valid
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(69,23-69,25)
        (PulseCore.Preorder.qhistory uu___309 @x3 @x4 (Prims.Nil uu___309 @x3)))))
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.extends_nil, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm___item__one (Universe Term Term) Term)
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm'__item__one; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(31,2-31,5); use=FStar.PCM.fst(31,2-31,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2) (FStar.PCM.Mkpcm__@one @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm__@one))
  :named proj_equation_FStar.PCM.Mkpcm__@one))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___144 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.extends @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.extends @u0 @x1 @x2))
    :qid @kick_partial_app_240af8666b2a16e6f74f9507970cd53f))
  :named @kick_partial_app_240af8666b2a16e6f74f9507970cd53f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.p_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.p_composable @u0 @x1 @x2))
    :qid @kick_partial_app_734a96aa014d81a5bb93d7789e684925))
  :named @kick_partial_app_734a96aa014d81a5bb93d7789e684925))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_74180c754b52f72e8dc3f737d62dd301))
  :named @kick_partial_app_74180c754b52f72e8dc3f737d62dd301))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_7fa77e521b8e51fb13ecbce1d8654db7))
  :named @kick_partial_app_7fa77e521b8e51fb13ecbce1d8654db7))
; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *)
;   forall (x: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p).
;     (* - Could not prove post-condition *)
;     forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).composable x
;             (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).one /\
;           (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).op x
;             (Pulse.Lib.PCM.FractionalPreorder.fp_pcm' p).one ==
;           x ==>
;           p pure_result) ==>
;       (forall (k: Prims.pure_post Prims.unit).
;           (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;           (~(Some? x._1) /\ ~(None? x._1) ==> Prims.l_False) /\
;           (forall (b: PulseCore.FractionalPermission.perm) (b: PulseCore.Preorder.hist p).
;               x == (FStar.Pervasives.Native.Some b, b) ==>
;               (forall (pure_result: Prims.unit). PulseCore.Preorder.extends b [] ==> k pure_result)) /\
;           (~(Some? x._1) ==>
;             (forall (b: PulseCore.Preorder.hist p).
;                 x == (FStar.Pervasives.Native.None, b) ==>
;                 (forall (pure_result: Prims.unit).
;                     PulseCore.Preorder.p_composable p b [] /\ PulseCore.Preorder.p_op p b [] == b ==>
;                     k pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let fp_lem_is_unit’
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
      (and (HasType @x0 (Tm_type uu___144)) (HasType @x1 (FStar.Preorder.preorder uu___144 @x0)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(76,2-79,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(76,2-79,27)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___144 @x0 @x1))
         ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(76,2-79,27)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 (Prims.pure_post U_zero Prims.unit))
             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (or label_1 (HasType @x4 Prims.unit))
                 ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                 (or
                  label_2
                  ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                  (Valid
                   ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___144)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___144 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___144 @x0 @x1))
                     @x2)
                    (FStar.PCM.__proj__Mkpcm___item__one
                     uu___144
                     (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___144 @x0 @x1)
                     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___144 @x0 @x1)))))
                 ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                 (or
                  label_3
                  ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm___item__op@tok uu___144)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___144 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___144 @x0 @x1))
                     @x2)
                    (FStar.PCM.__proj__Mkpcm___item__one
                     uu___144
                     (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___144 @x0 @x1)
                     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ uu___144 @x0 @x1)))
                   @x2)))
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                 (ApplyTT @x3 @x4)))
               :pattern
                (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                 (Valid
                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                  (ApplyTT @x3 @x4)))
               :qid @query.3)))
            ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 (Prims.pure_post U_zero Prims.unit))
                ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                (forall ((@x5 Term))
                 (! (implies
                   ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                   (Valid
                    ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                    (ApplyTT @x3 @x5))
                   ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                    (ApplyTT @x4 @x5)))
                  :weight 0
                  :pattern ((ApplyTT @x4 @x5))
                  :qid @query.5)))
               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
               (and
                (implies
                 ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-79,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-79,11)
                 (and
                  ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-78,13); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-78,13)
                  (not
                   ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-78,13); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-78,13)
                   (BoxBool_proj_0
                    (FStar.Pervasives.Native.uu___is_Some
                     U_zero
                     PulseCore.FractionalPermission.perm
                     (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                      U_zero
                      uu___144
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___144 @x0 @x1)
                      @x2))))
                  ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(79,4-79,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,4-79,11)
                  (not
                   ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(79,4-79,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,4-79,11)
                   (BoxBool_proj_0
                    (FStar.Pervasives.Native.uu___is_None
                     U_zero
                     PulseCore.FractionalPermission.perm
                     (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                      U_zero
                      uu___144
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___144 @x0 @x1)
                      @x2)))))
                 label_4)
                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 PulseCore.FractionalPermission.perm)
                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (PulseCore.Preorder.hist uu___144 @x0 @x1))
                       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(76,6-78,13); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,8-78,13)
                       (=
                        @x2
                        (FStar.Pervasives.Native.Mktuple2
                         U_zero
                         uu___144
                         (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                         (PulseCore.Preorder.hist uu___144 @x0 @x1)
                         (FStar.Pervasives.Native.Some
                          U_zero
                          PulseCore.FractionalPermission.perm
                          @x5)
                         @x6)))
                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,17-78,28)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 Prims.unit)
                          ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,10-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,17-78,28)
                          (Valid
                           ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(69,10-69,26); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,17-78,28)
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT (ApplyTT (PulseCore.Preorder.extends@tok uu___144) @x0) @x1)
                             @x6)
                            (Prims.Nil uu___144 @x0))))
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,17-78,28)
                         (Valid
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,17-78,28)
                          (ApplyTT @x4 @x7)))
                        :qid @query.8)))
                     :qid @query.7)))
                  :qid @query.6))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                 (not
                  ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-78,13); use=Pulse.Lib.PCM.FractionalPreorder.fst(78,4-78,13)
                  (BoxBool_proj_0
                   (FStar.Pervasives.Native.uu___is_Some
                    U_zero
                    PulseCore.FractionalPermission.perm
                    (FStar.Pervasives.Native.__proj__Mktuple2__item___1
                     U_zero
                     uu___144
                     (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                     (PulseCore.Preorder.hist uu___144 @x0 @x1)
                     @x2))))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (PulseCore.Preorder.hist uu___144 @x0 @x1))
                     ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(76,6-79,11); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,8-79,11)
                     (=
                      @x2
                      (FStar.Pervasives.Native.Mktuple2
                       U_zero
                       uu___144
                       (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                       (PulseCore.Preorder.hist uu___144 @x0 @x1)
                       (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
                       @x5)))
                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,15-79,23)
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType @x6 Prims.unit)
                        ;; def=PulseCore.Preorder.fst(148,20-148,39); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,15-79,23)
                        (Valid
                         ;; def=PulseCore.Preorder.fst(148,20-148,39); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,15-79,23)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (ApplyTT (PulseCore.Preorder.p_composable@tok uu___144) @x0) @x1)
                           @x5)
                          (Prims.Nil uu___144 @x0)))
                        ;; def=PulseCore.Preorder.fst(148,43-148,59); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,15-79,23)
                        (=
                         (PulseCore.Preorder.p_op uu___144 @x0 @x1 @x5 (Prims.Nil uu___144 @x0))
                         @x5))
                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,15-79,23)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(79,15-79,23)
                        (ApplyTT @x4 @x6)))
                      :qid @query.10)))
                   :qid @query.9)))))
              :qid @query.4)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.PCM.Mkpcm (Universe Term Term Term Term Term Term Term) Term)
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
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.fp_pcm (Universe Term Term) Term)
(declare-fun Tm_abs_4d7461c84c1410d28d3e23e60453127f (Universe Term Term) Term)
(declare-fun Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 (Universe Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_b402a0755c8a9078b07ea118441825c6 (Universe Term Term) Term)
(declare-fun Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 (Universe Term Term) Term)
(declare-fun Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 (Universe Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; _: pcm_carrier p -> prop
(declare-fun Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d (Universe Term Term) Term)
; x: a -> y: a{p.composable x y} -> FStar.Pervasives.Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> FStar.Pervasives.Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_e999f29571cb29862018b18f47c1eeaf (Universe Term Term Term Term) Term)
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
;;; Fact-ids: Name PulseCore.Preorder.induces_preorder; Namespace PulseCore.Preorder
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_12c4531de274dc7bb11068ec0d91e169))
  :named @kick_partial_app_12c4531de274dc7bb11068ec0d91e169))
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
; interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,44-51,59); use=Pulse.Lib.PCM.FractionalPreorder.fst(82,2-87,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u1 @x2 @x3))
     (and
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,44-51,59); use=Pulse.Lib.PCM.FractionalPreorder.fst(82,2-87,27)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid
         Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u1 @x2 @x3)))
    :qid Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
  :named Pulse.Lib.PCM.FractionalPreorder_interpretation_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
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
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 158 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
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
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2)
     (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2)
     (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2)
     (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2)
     (Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 @u0 @x1 @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
; Equation for Pulse.Lib.PCM.FractionalPreorder.fp_pcm
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2)
     (FStar.PCM.Mkpcm
      @u0
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2)
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2)
      (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 159 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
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
; interpretation_Tm_abs_4d7461c84c1410d28d3e23e60453127f
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u1 @x2 @x3) @x0) Prims.l_True)
    :pattern ((ApplyTT (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
  :named interpretation_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
; interpretation_Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(77,2-79,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= (ApplyTT (Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 @u1 @x2 @x3) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20))
  :named interpretation_Tm_abs_6f2c9ea719ecf88d2ce384efd59f3d20))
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
; interpretation_Tm_abs_b402a0755c8a9078b07ea118441825c6
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u3 @x4 @x5) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u3 @x4 @x5) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_b402a0755c8a9078b07ea118441825c6))
  :named interpretation_Tm_abs_b402a0755c8a9078b07ea118441825c6))
; interpretation_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (= (ApplyTT (ApplyTT (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u2 @x3 @x4) @x0) @x1) Tm_unit)
    :pattern ((ApplyTT (ApplyTT (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u2 @x3 @x4) @x0) @x1))
    :qid interpretation_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
  :named interpretation_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
; interpretation_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u3 @x4 @x5) @x0) @x1) @x2)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u3 @x4 @x5) @x0) @x1) @x2))
    :qid interpretation_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
  :named interpretation_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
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
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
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
; kinding_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(51,44-51,59); use=Pulse.Lib.PCM.FractionalPreorder.fst(82,2-87,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
  :named kinding_Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d))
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
; tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (and
     (IsTotFun (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2))
     ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(65,15-65,17)
     (forall ((@x3 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2) @x3))
       :pattern ((ApplyTT (Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2) @x3))
       :qid tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6.1)))
    :pattern ((Tm_abs_b402a0755c8a9078b07ea118441825c6 @u0 @x1 @x2))
    :qid tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6))
  :named tot_fun_Tm_abs_b402a0755c8a9078b07ea118441825c6))
; tot_fun_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15); use=Pulse.Lib.PCM.FractionalPreorder.fst(58,13-58,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (IsTotFun (Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u0 @x1 @x2))
    :pattern ((Tm_abs_c21cc9bf50cd4a59ab6919d038a55184 @u0 @x1 @x2))
    :qid tot_fun_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
  :named tot_fun_Tm_abs_c21cc9bf50cd4a59ab6919d038a55184))
; tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (and
     (IsTotFun (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2))
     ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17); use=Pulse.Lib.PCM.FractionalPreorder.fst(62,15-62,17)
     (forall ((@x3 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2) @x3))
       :pattern ((ApplyTT (Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2) @x3))
       :qid tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734.1)))
    :pattern ((Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734 @u0 @x1 @x2))
    :qid tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
  :named tot_fun_Tm_abs_d5ffb56704c0bf00d4f805c0c0ada734))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(61,4-61,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_l
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_l))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(64,4-64,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_r
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_assoc_r))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22); use=Pulse.Lib.PCM.FractionalPreorder.fst(57,4-57,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2)
      (FStar.PCM.lem_commutative
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_commutative))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(75,4-75,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2)
      (FStar.PCM.lem_is_unit
       @u0
       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)
       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm_ @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_lem_is_unit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10); use=Pulse.Lib.PCM.FractionalPreorder.fst(81,4-81,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Preorder.preorder @u0 @x1)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2)
      (FStar.PCM.pcm @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u0 @x1 @x2))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.fp_pcm))
; typing_Tm_abs_4d7461c84c1410d28d3e23e60453127f
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.fp_pcm; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(87,21-87,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_4d7461c84c1410d28d3e23e60453127f @u0 @x1 @x2)
     (Tm_arrow_a90f6cba0627ebd7b8ad44c8f3a5ee3d @u0 @x1 @x2))
    :pattern ((Tm_abs_4d7461c84c1410d28d3e23e60453127f @u0 @x1 @x2))
    :qid typing_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
  :named typing_Tm_abs_4d7461c84c1410d28d3e23e60453127f))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___138 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_d998c999a795141233f94c4f400f19fb (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(91,14-91,42); use=Pulse.Lib.PCM.FractionalPreorder.fst(91,14-91,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_d998c999a795141233f94c4f400f19fb @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d998c999a795141233f94c4f400f19fb @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d998c999a795141233f94c4f400f19fb))
  :named refinement_kinding_Tm_refine_d998c999a795141233f94c4f400f19fb))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(91,14-91,42); use=Pulse.Lib.PCM.FractionalPreorder.fst(91,14-91,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d998c999a795141233f94c4f400f19fb @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(91,21-91,39); use=Pulse.Lib.PCM.FractionalPreorder.fst(91,21-91,39)
      (Valid
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(91,21-91,39); use=Pulse.Lib.PCM.FractionalPreorder.fst(91,21-91,39)
       (PulseCore.Preorder.qhistory @u2 @x3 @x4 (Prims.Cons @u2 @x3 @x1 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d998c999a795141233f94c4f400f19fb @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_d998c999a795141233f94c4f400f19fb))
  :named refinement_interpretation_Tm_refine_d998c999a795141233f94c4f400f19fb))
; haseq for Tm_refine_d998c999a795141233f94c4f400f19fb
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(91,14-91,42); use=Pulse.Lib.PCM.FractionalPreorder.fst(91,14-91,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d998c999a795141233f94c4f400f19fb @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d998c999a795141233f94c4f400f19fb @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_d998c999a795141233f94c4f400f19fb))
  :named haseqTm_refine_d998c999a795141233f94c4f400f19fb))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_9cd16a994b0446b008c3f9cca21f83fc))
  :named @kick_partial_app_9cd16a994b0446b008c3f9cca21f83fc))
(declare-fun Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_418b1cffbcba5f82fb32c9054cf82db0))
  :named refinement_kinding_Tm_refine_418b1cffbcba5f82fb32c9054cf82db0))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2)
          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u2 @x3 @x4))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
       (FStar.PCM.compatible
        @u2
        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4)
        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u2 @x3 @x4)
        (FStar.Pervasives.Native.Mktuple2
         U_zero
         @u2
         (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
         (PulseCore.Preorder.hist @u2 @x3 @x4)
         (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm (BoxReal 1.0))
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_418b1cffbcba5f82fb32c9054cf82db0))
  :named refinement_interpretation_Tm_refine_418b1cffbcba5f82fb32c9054cf82db0))
; haseq for Tm_refine_418b1cffbcba5f82fb32c9054cf82db0
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_418b1cffbcba5f82fb32c9054cf82db0))
  :named haseqTm_refine_418b1cffbcba5f82fb32c9054cf82db0))

(declare-fun Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4cf470bb4f1eefd565c5996f07201cd8))
  :named refinement_kinding_Tm_refine_4cf470bb4f1eefd565c5996f07201cd8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4))
      ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
       (FStar.PCM.composable
        @u2
        (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u2 @x3 @x4)
        (Pulse.Lib.PCM.FractionalPreorder.fp_pcm @u2 @x3 @x4)
        (FStar.Pervasives.Native.Mktuple2
         U_zero
         @u2
         (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
         (PulseCore.Preorder.hist @u2 @x3 @x4)
         (FStar.Pervasives.Native.Some U_zero PulseCore.FractionalPermission.perm (BoxReal 1.0))
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4cf470bb4f1eefd565c5996f07201cd8))
  :named refinement_interpretation_Tm_refine_4cf470bb4f1eefd565c5996f07201cd8))
; haseq for Tm_refine_4cf470bb4f1eefd565c5996f07201cd8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_4cf470bb4f1eefd565c5996f07201cd8))
  :named haseqTm_refine_4cf470bb4f1eefd565c5996f07201cd8))
; Encoding query formula : forall (a: Type)
;   (p: FStar.Preorder.preorder a)
;   (t0: PulseCore.Preorder.hist p)
;   (v: a{PulseCore.Preorder.qhistory p (v :: t0)}).
;   PulseCore.Preorder.qhistory p (v :: t0) /\
;   (forall (_:
;       v:
;       Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p
;         { (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).refine v /\
;           FStar.PCM.compatible (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;             (FStar.Pervasives.Native.Some 1.0R,
;             t0)
;             v }).
;       (* - Could not prove post-condition *)
;       PulseCore.Preorder.qhistory p (v :: t0) /\
;       (forall (return_val: PulseCore.Preorder.hist p).
;           return_val == v :: t0 ==>
;           (forall (any_result:
;               FStar.Pervasives.Native.option PulseCore.FractionalPermission.perm &
;               PulseCore.Preorder.hist p).
;               (FStar.Pervasives.Native.Some 1.0R, v :: t0) == any_result ==>
;               (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p).refine (FStar.Pervasives.Native.Some 1.0R,
;                 v :: t0) /\
;               FStar.PCM.compatible (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;                 (FStar.Pervasives.Native.Some 1.0R,
;                 v :: t0)
;                 (FStar.Pervasives.Native.Some 1.0R,
;                 v :: t0) /\
;               (forall (frame:
;                   Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p
;                     { FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;                         (FStar.Pervasives.Native.Some 1.0R,
;                         t0)
;                         frame }).
;                   {:pattern
; 
;                     FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;                       (FStar.Pervasives.Native.Some 1.0R,
;                       t0)
;                       frame}
;                   FStar.PCM.composable (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;                     (FStar.Pervasives.Native.Some 1.0R,
;                     v :: t0)
;                     frame /\
;                   (FStar.PCM.op (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;                       (FStar.Pervasives.Native.Some 1.0R,
;                       t0)
;                       frame ==
;                     _ ==>
;                     FStar.PCM.op (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;                       (FStar.Pervasives.Native.Some 1.0R,
;                       v :: t0)
;                       frame ==
;                     (FStar.Pervasives.Native.Some 1.0R,
;                     v :: t0))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_frame_preserving_upd’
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
       (HasType @x0 (Tm_type uu___138))
       (HasType @x1 (FStar.Preorder.preorder uu___138 @x0))
       (HasType @x2 (PulseCore.Preorder.hist uu___138 @x0 @x1))
       (HasType @x3 (Tm_refine_d998c999a795141233f94c4f400f19fb uu___138 @x0 @x1 @x2)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(92,64-93,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(92,64-93,27)
      (and
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(92,64-92,69)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
        (Valid
         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
         (PulseCore.Preorder.qhistory uu___138 @x0 @x1 (Prims.Cons uu___138 @x0 @x3 @x2))))
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 uu___138 @x0 @x1 @x2))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
          (and
           ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,22-93,27)
           (or
            label_2
            ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
            (Valid
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
             (PulseCore.Preorder.qhistory uu___138 @x0 @x1 (Prims.Cons uu___138 @x0 @x3 @x2))))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (PulseCore.Preorder.hist uu___138 @x0 @x1))
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
               (= @x5 (Prims.Cons uu___138 @x0 @x3 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___138
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___138 @x0 @x1)))
                  ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (=
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    uu___138
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___138 @x0 @x1)
                    (FStar.Pervasives.Native.Some
                     U_zero
                     PulseCore.FractionalPermission.perm
                     (BoxReal 1.0))
                    (Prims.Cons uu___138 @x0 @x3 @x2))
                   @x6))
                 ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                 (and
                  ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (or
                   label_3
                   ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                   (Valid
                    ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___138)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1))
                     (FStar.Pervasives.Native.Mktuple2
                      U_zero
                      uu___138
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___138 @x0 @x1)
                      (FStar.Pervasives.Native.Some
                       U_zero
                       PulseCore.FractionalPermission.perm
                       (BoxReal 1.0))
                      (Prims.Cons uu___138 @x0 @x3 @x2)))))
                  ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (or
                   label_4
                   ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                   (Valid
                    ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                    (FStar.PCM.compatible
                     uu___138
                     (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                     (FStar.Pervasives.Native.Mktuple2
                      U_zero
                      uu___138
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___138 @x0 @x1)
                      (FStar.Pervasives.Native.Some
                       U_zero
                       PulseCore.FractionalPermission.perm
                       (BoxReal 1.0))
                      (Prims.Cons uu___138 @x0 @x3 @x2))
                     (FStar.Pervasives.Native.Mktuple2
                      U_zero
                      uu___138
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___138 @x0 @x1)
                      (FStar.Pervasives.Native.Some
                       U_zero
                       PulseCore.FractionalPermission.perm
                       (BoxReal 1.0))
                      (Prims.Cons uu___138 @x0 @x3 @x2)))))
                  ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 uu___138 @x0 @x1 @x2))
                     ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                     (and
                      ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                      (or
                       label_5
                       ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                       (Valid
                        ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                        (FStar.PCM.composable
                         uu___138
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                         (FStar.Pervasives.Native.Mktuple2
                          U_zero
                          uu___138
                          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                          (PulseCore.Preorder.hist uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Some
                           U_zero
                           PulseCore.FractionalPermission.perm
                           (BoxReal 1.0))
                          (Prims.Cons uu___138 @x0 @x3 @x2))
                         @x7)))
                      (implies
                       ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                       (=
                        (FStar.PCM.op
                         uu___138
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                         (FStar.Pervasives.Native.Mktuple2
                          U_zero
                          uu___138
                          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                          (PulseCore.Preorder.hist uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Some
                           U_zero
                           PulseCore.FractionalPermission.perm
                           (BoxReal 1.0))
                          @x2)
                         @x7)
                        @x4)
                       ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                       (or
                        label_6
                        ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                        (=
                         (FStar.PCM.op
                          uu___138
                          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Mktuple2
                           U_zero
                           uu___138
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___138 @x0 @x1)
                           (FStar.Pervasives.Native.Some
                            U_zero
                            PulseCore.FractionalPermission.perm
                            (BoxReal 1.0))
                           (Prims.Cons uu___138 @x0 @x3 @x2))
                          @x7)
                         (FStar.Pervasives.Native.Mktuple2
                          U_zero
                          uu___138
                          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                          (PulseCore.Preorder.hist uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Some
                           U_zero
                           PulseCore.FractionalPermission.perm
                           (BoxReal 1.0))
                          (Prims.Cons uu___138 @x0 @x3 @x2)))))))
                    :pattern
                     ((FStar.PCM.composable
                       uu___138
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                       (FStar.Pervasives.Native.Mktuple2
                        U_zero
                        uu___138
                        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                        (PulseCore.Preorder.hist uu___138 @x0 @x1)
                        (FStar.Pervasives.Native.Some
                         U_zero
                         PulseCore.FractionalPermission.perm
                         (BoxReal 1.0))
                        @x2)
                       @x7))
                    :qid @query.4))))
                :qid @query.3)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.mk_frame_preserving_upd, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___138))
       (HasType @x1 (FStar.Preorder.preorder uu___138 @x0))
       (HasType @x2 (PulseCore.Preorder.hist uu___138 @x0 @x1))
       (HasType @x3 (Tm_refine_d998c999a795141233f94c4f400f19fb uu___138 @x0 @x1 @x2)))
      ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(92,64-93,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(92,64-93,27)
      (and
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(92,64-92,69)
       (or
        label_1
        ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
        (Valid
         ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
         (PulseCore.Preorder.qhistory uu___138 @x0 @x1 (Prims.Cons uu___138 @x0 @x3 @x2))))
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,2-93,27)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_418b1cffbcba5f82fb32c9054cf82db0 uu___138 @x0 @x1 @x2))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
          (and
           ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,22-93,27)
           (or
            label_2
            ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
            (Valid
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
             (PulseCore.Preorder.qhistory uu___138 @x0 @x1 (Prims.Cons uu___138 @x0 @x3 @x2))))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
           (forall ((@x5 Term))
            (! (implies
              (and
               (HasType @x5 (PulseCore.Preorder.hist uu___138 @x0 @x1))
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
               (= @x5 (Prims.Cons uu___138 @x0 @x3 @x2)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
              (forall ((@x6 Term))
               (! (implies
                 (and
                  (HasType
                   @x6
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___138
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___138 @x0 @x1)))
                  ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (=
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    uu___138
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___138 @x0 @x1)
                    (FStar.Pervasives.Native.Some
                     U_zero
                     PulseCore.FractionalPermission.perm
                     (BoxReal 1.0))
                    (Prims.Cons uu___138 @x0 @x3 @x2))
                   @x6))
                 ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                 (and
                  ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (or
                   label_3
                   ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                   (Valid
                    ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___138)
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1))
                      (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1))
                     (FStar.Pervasives.Native.Mktuple2
                      U_zero
                      uu___138
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___138 @x0 @x1)
                      (FStar.Pervasives.Native.Some
                       U_zero
                       PulseCore.FractionalPermission.perm
                       (BoxReal 1.0))
                      (Prims.Cons uu___138 @x0 @x3 @x2)))))
                  ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (or
                   label_4
                   ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                   (Valid
                    ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                    (FStar.PCM.compatible
                     uu___138
                     (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                     (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                     (FStar.Pervasives.Native.Mktuple2
                      U_zero
                      uu___138
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___138 @x0 @x1)
                      (FStar.Pervasives.Native.Some
                       U_zero
                       PulseCore.FractionalPermission.perm
                       (BoxReal 1.0))
                      (Prims.Cons uu___138 @x0 @x3 @x2))
                     (FStar.Pervasives.Native.Mktuple2
                      U_zero
                      uu___138
                      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                      (PulseCore.Preorder.hist uu___138 @x0 @x1)
                      (FStar.Pervasives.Native.Some
                       U_zero
                       PulseCore.FractionalPermission.perm
                       (BoxReal 1.0))
                      (Prims.Cons uu___138 @x0 @x3 @x2)))))
                  ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                  (forall ((@x7 Term))
                   (! (implies
                     (HasType @x7 (Tm_refine_4cf470bb4f1eefd565c5996f07201cd8 uu___138 @x0 @x1 @x2))
                     ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                     (and
                      ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                      (or
                       label_5
                       ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                       (Valid
                        ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                        (FStar.PCM.composable
                         uu___138
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                         (FStar.Pervasives.Native.Mktuple2
                          U_zero
                          uu___138
                          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                          (PulseCore.Preorder.hist uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Some
                           U_zero
                           PulseCore.FractionalPermission.perm
                           (BoxReal 1.0))
                          (Prims.Cons uu___138 @x0 @x3 @x2))
                         @x7)))
                      (implies
                       ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                       (=
                        (FStar.PCM.op
                         uu___138
                         (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                         (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                         (FStar.Pervasives.Native.Mktuple2
                          U_zero
                          uu___138
                          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                          (PulseCore.Preorder.hist uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Some
                           U_zero
                           PulseCore.FractionalPermission.perm
                           (BoxReal 1.0))
                          @x2)
                         @x7)
                        @x4)
                       ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                       (or
                        label_6
                        ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.FractionalPreorder.fst(93,11-93,20)
                        (=
                         (FStar.PCM.op
                          uu___138
                          (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                          (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Mktuple2
                           U_zero
                           uu___138
                           (FStar.Pervasives.Native.option
                            U_zero
                            PulseCore.FractionalPermission.perm)
                           (PulseCore.Preorder.hist uu___138 @x0 @x1)
                           (FStar.Pervasives.Native.Some
                            U_zero
                            PulseCore.FractionalPermission.perm
                            (BoxReal 1.0))
                           (Prims.Cons uu___138 @x0 @x3 @x2))
                          @x7)
                         (FStar.Pervasives.Native.Mktuple2
                          U_zero
                          uu___138
                          (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                          (PulseCore.Preorder.hist uu___138 @x0 @x1)
                          (FStar.Pervasives.Native.Some
                           U_zero
                           PulseCore.FractionalPermission.perm
                           (BoxReal 1.0))
                          (Prims.Cons uu___138 @x0 @x3 @x2)))))))
                    :pattern
                     ((FStar.PCM.composable
                       uu___138
                       (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___138 @x0 @x1)
                       (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___138 @x0 @x1)
                       (FStar.Pervasives.Native.Mktuple2
                        U_zero
                        uu___138
                        (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                        (PulseCore.Preorder.hist uu___138 @x0 @x1)
                        (FStar.Pervasives.Native.Some
                         U_zero
                         PulseCore.FractionalPermission.perm
                         (BoxReal 1.0))
                        @x2)
                       @x7))
                    :qid @query.4))))
                :qid @query.3)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.mk_frame_preserving_upd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.FractionalPreorder.snapshot (Universe Term Term Term) Term)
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
; Equation for Pulse.Lib.PCM.FractionalPreorder.snapshot
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.snapshot; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(95,4-95,12); use=Pulse.Lib.PCM.FractionalPreorder.fst(95,4-95,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.snapshot @u0 @x1 @x2 @x3)
     (FStar.Pervasives.Native.Mktuple2
      U_zero
      @u0
      (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
      (PulseCore.Preorder.hist @u0 @x1 @x2)
      (FStar.Pervasives.Native.None U_zero PulseCore.FractionalPermission.perm)
      (FStar.Pervasives.Native.snd
       U_zero
       @u0
       (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
       (PulseCore.Preorder.hist @u0 @x1 @x2)
       @x3)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.snapshot @u0 @x1 @x2 @x3))
    :qid equation_Pulse.Lib.PCM.FractionalPreorder.snapshot))
  :named equation_Pulse.Lib.PCM.FractionalPreorder.snapshot))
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
;;; Fact-ids: Name Pulse.Lib.PCM.FractionalPreorder.snapshot; Namespace Pulse.Lib.PCM.FractionalPreorder
(assert
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(95,4-95,12); use=Pulse.Lib.PCM.FractionalPreorder.fst(95,4-95,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)))
     (HasType
      (Pulse.Lib.PCM.FractionalPreorder.snapshot @u0 @x1 @x2 @x3)
      (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.snapshot @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.PCM.FractionalPreorder.snapshot))
  :named typing_Pulse.Lib.PCM.FractionalPreorder.snapshot))
(push) ;; push{1
; universe local constant
(declare-fun uu___68 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a) (x: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.PCM.FractionalPreorder.snapshot x ==
;         Pulse.Lib.PCM.FractionalPreorder.snapshot (Pulse.Lib.PCM.FractionalPreorder.snapshot x) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let snapshot_idempotent’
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
       (HasType @x0 (Tm_type uu___68))
       (HasType @x1 (FStar.Preorder.preorder uu___68 @x0))
       (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___68 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(99,50-99,52)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(99,10-99,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(99,50-99,52)
              (or
               label_2
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(99,10-99,47); use=Pulse.Lib.PCM.FractionalPreorder.fst(99,50-99,52)
               (=
                (Pulse.Lib.PCM.FractionalPreorder.snapshot uu___68 @x0 @x1 @x2)
                (Pulse.Lib.PCM.FractionalPreorder.snapshot
                 uu___68
                 @x0
                 @x1
                 (Pulse.Lib.PCM.FractionalPreorder.snapshot uu___68 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(99,50-99,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(99,50-99,52)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(99,50-99,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(99,50-99,52)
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.snapshot_idempotent, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___56 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok @u0) @x1) @x2))
    :pattern ((Pulse.Lib.PCM.FractionalPreorder.pcm_composable @u0 @x1 @x2))
    :qid @kick_partial_app_a71183fe54230dd14e4958d7e18ad27d))
  :named @kick_partial_app_a71183fe54230dd14e4958d7e18ad27d))
; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a) (x: Pulse.Lib.PCM.FractionalPreorder.pcm_carrier p).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.PCM.FractionalPreorder.pcm_composable p
;           x
;           (Pulse.Lib.PCM.FractionalPreorder.snapshot x) ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let snapshot_duplicable’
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
       (HasType @x0 (Tm_type uu___56))
       (HasType @x1 (FStar.Preorder.preorder uu___56 @x0))
       (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___56 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(104,15-104,46); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
              (or
               label_2
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(104,15-104,46); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(104,15-104,46); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok uu___56) @x0)
                   @x1)
                  @x2)
                 (Pulse.Lib.PCM.FractionalPreorder.snapshot uu___56 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.snapshot_duplicable, 1)
; STATUS: unknown because (incomplete quantifiers)
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(push) ;; push{0
; <fuel='2' ifuel='2'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel (SFuel ZFuel))) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel (SFuel ZFuel))) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___56))
       (HasType @x1 (FStar.Preorder.preorder uu___56 @x0))
       (HasType @x2 (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___56 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(104,15-104,46); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
              (or
               label_2
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(104,15-104,46); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
               (Valid
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(104,15-104,46); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT (Pulse.Lib.PCM.FractionalPreorder.pcm_composable@tok uu___56) @x0)
                   @x1)
                  @x2)
                 (Pulse.Lib.PCM.FractionalPreorder.snapshot uu___56 @x0 @x1 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(104,50-104,52)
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.snapshot_duplicable, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___93 () Universe)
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
 (! ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(107,4-107,65); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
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
; Encoding query formula : forall (a: Type) (p: FStar.Preorder.preorder a).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       PulseCore.Preorder.qhistory p [] /\
;       (forall (return_val: PulseCore.Preorder.hist p).
;           return_val == [] ==>
;           (forall (any_result:
;               FStar.Pervasives.Native.option PulseCore.FractionalPermission.perm &
;               PulseCore.Preorder.hist p).
;               (FStar.Pervasives.Native.Some 1.0R, []) == any_result ==>
;               PulseCore.Preorder.qhistory p []))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.PCM.compatible (Pulse.Lib.PCM.FractionalPreorder.fp_pcm p)
;             (FStar.Pervasives.Native.Some 1.0R,
;             [])
;             (FStar.Pervasives.Native.Some 1.0R,
;             []) ==>
;           p pure_result) ==>
;       (forall (any_result: Prims.unit). p any_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let full_perm_empty_history_compatible’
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
      (and (HasType @x0 (Tm_type uu___93)) (HasType @x1 (FStar.Preorder.preorder uu___93 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
          (and
           ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(107,45-107,47)
           (or
            label_1
            ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
            (Valid
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
             (PulseCore.Preorder.qhistory uu___93 @x0 @x1 (Prims.Nil uu___93 @x0))))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (PulseCore.Preorder.hist uu___93 @x0 @x1))
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
               (= @x3 (Prims.Nil uu___93 @x0)))
              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
              (forall ((@x4 Term))
               (! (implies
                 (and
                  (HasType
                   @x4
                   (FStar.Pervasives.Native.tuple2
                    U_zero
                    uu___93
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___93 @x0 @x1)))
                  ;; def=FStar.PCM.fst(91,43-91,44); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
                  (=
                   (FStar.Pervasives.Native.Mktuple2
                    U_zero
                    uu___93
                    (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                    (PulseCore.Preorder.hist uu___93 @x0 @x1)
                    (FStar.Pervasives.Native.Some
                     U_zero
                     PulseCore.FractionalPermission.perm
                     (BoxReal 1.0))
                    (Prims.Nil uu___93 @x0))
                   @x4))
                 ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(107,61-107,63)
                 (or
                  label_2
                  ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(94,50-94,62); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
                   (PulseCore.Preorder.qhistory uu___93 @x0 @x1 (Prims.Nil uu___93 @x0)))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(107,10-107,65); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
               (or
                label_4
                ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(107,10-107,65); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
                (Valid
                 ;; def=Pulse.Lib.PCM.FractionalPreorder.fst(107,10-107,65); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
                 (FStar.PCM.compatible
                  uu___93
                  (Pulse.Lib.PCM.FractionalPreorder.pcm_carrier uu___93 @x0 @x1)
                  (Pulse.Lib.PCM.FractionalPreorder.fp_pcm uu___93 @x0 @x1)
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   uu___93
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___93 @x0 @x1)
                   (FStar.Pervasives.Native.Some
                    U_zero
                    PulseCore.FractionalPermission.perm
                    (BoxReal 1.0))
                   (Prims.Nil uu___93 @x0))
                  (FStar.Pervasives.Native.Mktuple2
                   U_zero
                   uu___93
                   (FStar.Pervasives.Native.option U_zero PulseCore.FractionalPermission.perm)
                   (PulseCore.Preorder.hist uu___93 @x0 @x1)
                   (FStar.Pervasives.Native.Some
                    U_zero
                    PulseCore.FractionalPermission.perm
                    (BoxReal 1.0))
                   (Prims.Nil uu___93 @x0))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.FractionalPreorder.fst(108,2-108,4)
                (ApplyTT @x2 @x3)))
             :qid @query.5)))
          ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
          (forall ((@x3 Term))
           (! (implies
             (HasType @x3 Prims.unit)
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (Valid
              ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
              (ApplyTT @x2 @x3)))
            :qid @query.6)))
         :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.PCM.FractionalPreorder.full_perm_empty_history_compatible, 1)
; STATUS: unsat
